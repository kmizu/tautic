package tautic.tooling

import java.nio.file.{Files, NoSuchFileException, Path}
import java.nio.file.attribute.{BasicFileAttributes, FileTime}
import scala.collection.mutable

private[tooling] final case class WatchBatch(updated: List[FileCheckOutcome], total: Int, failed: Int)

/** Keep failed lookups too: a missing module can appear outside the watched root. */
private[tooling] final class ProjectWatch(root: Path, paths: List[Path], strict: Boolean) {
  private type Stamp = Option[(FileTime, Long)]
  private var previous = Map.empty[Path, Stamp]
  private var dependencies = Map.empty[Path, Set[Path]]
  private var failures = Set.empty[Path]
  private var initial = true

  private def stamp(path: Path): Stamp =
    try {
      val a = Files.readAttributes(path, classOf[BasicFileAttributes])
      Option.when(a.isRegularFile)((a.lastModifiedTime, a.size))
    } catch {
      case _: NoSuchFileException => None
    }

  def poll(): Option[WatchBatch] = {
    val files = ProjectTooling.discoverTautFiles(root)
    val active = files.toSet
    val observed = mutable.Map.empty[Path, Stamp]
    def observe(p: Path): Stamp = observed.getOrElseUpdate(p, stamp(p))
    def changed(p: Path): Boolean = !previous.get(p).contains(observe(p))
    val dirty = files.filter(f => !dependencies.contains(f) || changed(f) || dependencies(f).exists(changed))
    if (!initial && dirty.isEmpty && active == dependencies.keySet) return None

    // Commit only after a complete scan so a save-by-replace race can be retried.
    var next = dependencies.filter((f, _) => active(f))
    val results = dirty.map { file =>
      observe(file)
      val imports = mutable.Set.empty[Path]
      val outcome = ProjectTooling.checkOne(file, paths, strict, onLookup = (path, _) => {
        observe(path)
        imports += path
      })
      next = next.updated(file, imports.toSet)
      outcome
    }
    val tracked = active ++ next.valuesIterator.flatten
    previous = tracked.iterator.map(p => p -> observed.getOrElse(p, previous(p))).toMap
    dependencies = next
    failures = (failures.intersect(active) -- dirty) ++ results.filterNot(_.ok).map(_.file)
    initial = false
    Some(WatchBatch(results, active.size, failures.size))
  }
}
