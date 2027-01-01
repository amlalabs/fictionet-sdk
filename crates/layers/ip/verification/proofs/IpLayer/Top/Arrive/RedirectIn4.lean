import IpLayer.Top.Arrive.Redirect4
import IpLayer.Top.Form.Taken

/-! # The packet that brought the Redirect in force -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerHost IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {came more : List Whole.Below} {redirect : U32 × U32 × U8 × U32}

/-- The Redirect `redirect` came in one of the packets `came`: in a fragment, or in a whole ICMPv4 Redirect that quotes a
datagram for its destination. -/
def RedirectIn4 (came : List Whole.Below) (redirect : U32 × U32 × U8 × U32) : Prop :=
  ∃ p link, .input (.ipv4 p link) ∈ came ∧
    (Whole4 p → IsRedirect4 p ∧ redirect.2.1.val = be32 p (v4HeaderLen p + 24))

theorem RedirectIn4.mono (brought : RedirectIn4 came redirect) (sub : came ⊆ more) : RedirectIn4 more redirect :=
  let ⟨p, link, there, is⟩ := brought
  ⟨p, link, sub there, is⟩

/-- A Redirect in force after an IPv4 packet arrived was in force before, or came in it. -/
theorem arrive_redirectIn4 {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (laws : MemLaws mem)
    {ip ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {p : Slice U8} {cast link a}
    (run : (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused
      mem).arrive ip now (.Packet (.Ipv4 p cast)) = ok (a, ip')) (is : redirOf ip'.host = some redirect) :
    redirOf ip.host = some redirect ∨ RedirectIn4 [.input (.ipv4 (wire p.val) link)] redirect :=
  (arrive_redirect4 laws run).imp (·.symm.trans is) fun brings =>
    ⟨_, link, .head _, fun whole => ⟨brings.isRedirect whole, brings.quotes whole is⟩⟩

/-- An Echo Request that waits brings none. -/
theorem IpEvolvedState.ControlOnlyAt.no_redirect {c₀ : Config} {st : IpEvolvedState} {t : Nat} {p : List UInt8} {link}
    (control : st.ControlOnlyAt c₀ t (.input (.ipv4 p link))) : ¬ RedirectIn4 [.input (.ipv4 p link)] redirect := by
  rintro ⟨_, _, member, is⟩
  cases List.mem_singleton.mp member
  obtain ⟨_, _, _, _, whole, _, long, _, echo, _⟩ := control
  rw [byteAt_payload4 (by omega), Nat.add_zero, (is whole).1.2] at echo
  cases echo

end IpLayerTop
