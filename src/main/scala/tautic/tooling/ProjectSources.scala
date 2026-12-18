package tautic.tooling

import java.nio.file.{FileVisitResult, Files, Path, SimpleFileVisitor}
import java.nio.file.attribute.BasicFileAttributes
import scala.collection.mutable

/** Shared traversal for verification, build, watch and editor navigation.
  * Ignore generated subtrees relative to each requested root, never its ancestors.
  */
private[tautic] object ProjectSources {
  private val ignored = Set(".git", ".bloop", ".metals", ".idea", "target", "dist", "node_modules")

  def scan(roots: List[Path], bestEffort: Boolean = false, includeFileLinks: Boolean = false): List[Path] = {
    val found = mutable.Set.empty[Path]
    roots.foreach { root =>
      Files.walkFileTree(root, new SimpleFileVisitor[Path] {
        // Search may return partial results. Rename must fail on an incomplete traversal.
        override def visitFileFailed(file: Path, error: java.io.IOException): FileVisitResult =
          if (bestEffort) FileVisitResult.CONTINUE else throw error
        override def postVisitDirectory(dir: Path, error: java.io.IOException): FileVisitResult =
          if (bestEffort || error == null) FileVisitResult.CONTINUE else throw error
        override def preVisitDirectory(dir: Path, attrs: BasicFileAttributes): FileVisitResult =
          if (dir != root && ignored(dir.getFileName.toString)) FileVisitResult.SKIP_SUBTREE
          else FileVisitResult.CONTINUE
        override def visitFile(file: Path, attrs: BasicFileAttributes): FileVisitResult = {
          if (file.toString.endsWith(".taut") && (attrs.isRegularFile ||
              (includeFileLinks && attrs.isSymbolicLink && Files.isRegularFile(file)))) found += file
          FileVisitResult.CONTINUE
        }
      })
    }
    found.toList.sortBy(_.toString)
  }
}
