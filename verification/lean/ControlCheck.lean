import Tautic.ScalaControl

-- Run with an absolute path so include_str resolves from this directory.
-- Re-elaborated by verifyLean on every run, even when Lake reuses oleans.
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
def checkedIn := include_str "../../kernel/src/main/scala/tautic/kernel/LeanControl.scala"

theorem checked_source :
    checkedIn = Tautic.Control.Scala.source ∨
    checkedIn = Tautic.Control.Scala.source.replace "\n" "\r\n" := by
  first | left; decide +kernel | right; decide +kernel

#print axioms checked_source
