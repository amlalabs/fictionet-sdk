import IpLayer.Top.OnLink6
import StackProofs.Top.Accept.FinalStands

/-! A dial to a configured IPv6 network uses an on-link destination in IP's rules. -/

open Aeneas Aeneas.Std fictionet_core
open FictionetSpec.Ip

set_option autoImplicit false

namespace StackAccept.FinalOpen

open StackGlue.Poll StackAccept

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State}
  {m : PublicModel p} {g : Program} {r : Records} {d : Dial}

theorem on_link6 (stood : Stood codeOffsets s n state m g r) {st : IpLayerTop.IpEvolvedState}
    (run : ControlRun s.ip (ipStart s) r.ipLog st) (six : isV6 d.remote.address = true)
    (near : OnNetworkFrom state.ifaceState.cx.addressing d.source d.remote.address) :
    FictionetSpec.Ip.Host.onLinkTo6 (st.hostConfig s.ip) (RfcFormIpReading.ipAddrOf d.remote.address) = true := by
  rw [stood.with_.records.ipLog] at run
  have read := (StackAcceptJoin.settings_read stood.with_.reached stood.with_.holds.ip run).addresses6
  change _ = ipConfiguredCidrs6 state.ifaceState.stack.ip at read
  have applied := stood.with_.reached.lower.held
  have shown : requested6 state.ifaceState.cx.addressing = requested6 m.applied :=
    (congrArg requested6 applied.addresses).trans rfl
  rw [applied.configured6, ← shown] at read
  cases remote : d.remote.address with
  | V4 _ => rw [remote] at six; cases six
  | V6 b =>
    rw [remote] at near
    obtain ⟨_, member, -, same⟩ := near
    change _ ∈ (requested6 state.ifaceState.cx.addressing).map (fun e => (e.address.val, e.«prefix».val)) at member
    obtain ⟨cidr, given, rfl⟩ := List.mem_map.mp member
    refine IpLayerTop.onLinkTo6_of_configured (cidr := IpLayerSend.cidr6Of cidr) ?_ ?_
    · rw [read]
      exact List.mem_map_of_mem given
    · simp only [Host.Whole.onPrefix6, IpLayerSend.cidr6Of, beq_iff_eq]
      rw [show RfcFormIpReading.ipAddrOf (.V6 b) = IpLayerWire.wire b.val from rfl,
        ← IpLayerWire.u128_from_be_bytes_val b, IpLayerWire.beNat_natBytes,
        Nat.mod_eq_of_lt (show cidr.address.val < 256 ^ 16 from cidr.address.hBounds)]
      exact same

end StackAccept.FinalOpen
