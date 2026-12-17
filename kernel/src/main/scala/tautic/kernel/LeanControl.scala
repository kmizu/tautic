package tautic.kernel

// Generated from Tautic/Control.lean by Generate.lean.
private[kernel] object LeanControl {
  def beta(kernelEnv: KernelEnv, captured: List[Value], body: Term,
      argument: Value, fuel: NbE.Fuel): Value =
    NbE.evaluate(kernelEnv, argument :: captured, body, fuel)

  def openMany(kernelEnv: KernelEnv, captured: List[Value], body: Term,
      depth: Int, count: Int, fuel: NbE.Fuel): Value =
    NbE.evaluate(kernelEnv, (0 until count).foldLeft(captured) { (env, i) =>
      Value.VNeutral(NeutralHead.NVar(depth + i), Nil) :: env
    }, body, fuel)

  def iota(kernelEnv: KernelEnv, captured: List[Value], body: Term,
      arguments: List[Value], parameters: Int, fuel: NbE.Fuel): Value =
    NbE.evaluate(kernelEnv, arguments.drop(parameters).foldLeft(captured)((env, x) => x :: env), body, fuel)

  def unfoldBlock(kernelEnv: KernelEnv, captured: List[Value], body: Term,
      head: NeutralHead, spine: List[Eliminator], decreasing: Int,
      count: Int, self: Int => Value, fuel: NbE.Fuel): Value =
    if ((spine.forall { case Eliminator.EApp(_) => true; case _ => false } &&
        spine.lift(decreasing).exists { case Eliminator.EApp(Value.VCtor(_, _, _)) => true; case _ => false })) {
      NbE.applySpine(kernelEnv,
        NbE.evaluate(kernelEnv, (0 until count).foldLeft(captured)((env, i) => self(i) :: env), body, fuel),
        spine, fuel)
    } else Value.VNeutral(head, spine)
}
