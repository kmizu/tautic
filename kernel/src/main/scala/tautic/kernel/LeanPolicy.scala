package tautic.kernel

// Generated from verification/lean/Tautic/Policy.lean by Generate.lean.
private[kernel] object LeanPolicy {
  def levelOK(negative: Boolean, exhausted: Boolean): Boolean =
    !(negative || exhausted)

  def elimination(sourceProp: Boolean, targetProp: Boolean, singleton: Boolean): Boolean =
    ((!sourceProp || targetProp) || singleton)

  def singletonField(proof: Boolean, forced: Boolean): Boolean =
    (proof || forced)

  def primitiveBool(small: Boolean, closed: Boolean, trueFalse: Boolean, falseTrue: Boolean): Boolean =
    ((small && closed) && (trueFalse || falseTrue))

  def primitiveEq(prop: Boolean, canonicalParams: Boolean, canonicalIndex: Boolean, onlyRefl: Boolean): Boolean =
    ((prop && canonicalParams) && (canonicalIndex && onlyRefl))

  def recursiveChild(sameFamily: Boolean, tracked: Boolean, recursiveField: Boolean): Boolean =
    ((sameFamily && tracked) && recursiveField)

  def linearImplication(zeroCoefficients: Boolean, positiveConstant: Boolean, sameCoefficients: Boolean, enoughSlack: Boolean): Boolean =
    ((zeroCoefficients && positiveConstant) || (sameCoefficients && enoughSlack))
}
