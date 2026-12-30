import IpLayer.Top.Form.AdmissionView

/-! # The path of a frame, by its version -/

open IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

theorem frameKey4 {f : StackBoundary.Frame} (version : byteAt f.bytes 0 / 16 = 4) : frameKey f = Whole.key4 f.bytes := by
  simp [frameKey, version]

theorem frameKey6 {f : StackBoundary.Frame} (long : 40 ≤ f.bytes.length) (version : byteAt f.bytes 0 / 16 = 6) :
    frameKey f = Whole.key6 f.bytes := by simp [frameKey, version, long]

end IpLayerTop
