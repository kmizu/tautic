package tautic.runtime

import tautic.elab.ElabEnv
import tautic.kernel.*

final case class MachineActionMeta(
  actionName: String,
  ctorName: String,
  fnName: String,
  params: List[(String, Term)]
)

final case class MachineMeta(
  name: String,
  fields: List[(String, Term)],
  actions: List[MachineActionMeta],
  verifiedProperties: List[String]
)

object MachineDiscovery {
  def discoverMachines(env: ElabEnv): List[MachineMeta] = {
    val kEnv = env.kernelEnv
    kEnv.inductives.keys.toList.sorted.flatMap { name =>
      val initName = s"${name}_init"
      val invName = s"${name}_Inv"
      val alwaysName = s"${name}_always_valid"
      val actionIndName = s"${name}_Action"
      if (
        kEnv.defs.contains(initName) &&
        kEnv.defs.contains(invName) &&
        kEnv.defs.contains(alwaysName) &&
        kEnv.inductives.contains(actionIndName)
      ) {
        val stateInd = kEnv.inductives(name)
        val fields = stateInd.constructors.headOption.map(_.fields.map(f => (f.name, f.ty))).getOrElse(Nil)
        val actInd = kEnv.inductives(actionIndName)
        val actions = actInd.constructors.flatMap { ctor =>
          val lowerFirst =
            if (ctor.name.isEmpty) ctor.name
            else ctor.name.head.toLower.toString + ctor.name.tail
          val fnCandidate1 = s"${name}_$lowerFirst"
          val fnCandidate2 = s"${name}_${ctor.name}"
          val fnOpt =
            if (kEnv.defs.contains(fnCandidate1)) Some((lowerFirst, fnCandidate1))
            else if (kEnv.defs.contains(fnCandidate2)) Some((ctor.name, fnCandidate2))
            else None
          fnOpt.map { case (actName, fnName) =>
            MachineActionMeta(actName, ctor.name, fnName, ctor.fields.map(f => (f.name, f.ty)))
          }
        }
        val props = kEnv.defs.collect {
          case (dName, dEntry) if dEntry.isProperty && dName.startsWith(s"${name}_") => dName
        }.toList.sorted
        Some(MachineMeta(name, fields, actions, props))
      } else None
    }
  }
}
