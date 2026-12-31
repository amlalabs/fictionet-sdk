import IpLayer.Top.LastHop
import StackProofs.Top.Accept.NearDirect
import StackProofs.Top.Accept.RecordHop
import StackProofs.Top.Accept.SourceHeldNow
import StackProofs.Top.Glue.PollReaches
import StackProofs.Top.Glue.UdpMayGo

/-! # The way a datagram has when it is sent

IP's record names a first hop for a datagram exactly where IP finds a next hop (`hop_iff_reaches`), and so it does where the stack
finds a way (`reaches_of_way`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open FictionetSpec.Ip FictionetSpec.Ip.Host IpLayerTop
open RfcFormIpReading (ipAddrOf)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {s : Settings} {state : p.State} {m : PublicModel p} {r : Records}
  {source remote : addresses.Address}

/-- One run of IP's rules explains the record, and there a datagram has a first hop when `reaches` finds one, and else none. -/
theorem hop_iff_reaches (reached : PublicReached p state m) (holds : StackAcceptJoin.HoldsSettings s m) (log : r.ipLog = m.ipLog)
    (family : isV6 source = isV6 remote) : IpNow s r fun st =>
      HasWay s state.ifaceState.stack.last_now.val source remote st ↔ reachesOf state source remote = true := by
  obtain ⟨_, _, _, _, _, st, at_⟩ := reached.ipRel.1
  have inv := at_.inv.routed
  have reads := ip_reads state.ifaceState.stack.ip
  generalize now_ : state.ifaceState.stack.last_now = now
  have atNow {P : U64 → Prop} : (∃ clock : U64, clock.val = now.val ∧ P clock) ↔ P now :=
    ⟨fun ⟨_, is, holds⟩ => UScalar.eq_of_val_eq is ▸ holds, fun holds => ⟨now, rfl, holds⟩⟩
  unfold IpNow HasWay reachesOf
  rw [log, now_]
  refine ⟨st, holds.control (at_.control.reasons reached.covered).control, ?_⟩
  rw [holds.ip]
  simp only [atNow, firstHop_set6, at_.hostConfig_eq, at_.routes4Eq, at_.routes6Eq]
  cases source with
  | V4 a => cases remote with
    | V6 _ => cases family
    | V4 b =>
      obtain ⟨anyIp, addresses, routes⟩ := at_.reads_state reads
      have taken := IpEvolvedState.takenFrom4_view (view := { (ipHostView state.ifaceState.stack.ip.host).toIpAdmissionView
        with stored := now }) anyIp addresses routes (core.num.U32.from_be_bytes a) (core.num.U32.from_be_bytes b)
      dsimp only at taken ⊢
      rw [path_v4, taken, ← inv.reaches4_iff_hop reads 0#u8, Option.isSome_iff_exists]
      refine (exists_congr fun _ => inv.record_taken_hop4 at_.noStale4 reads (tos := 0#u8)).trans ?_
      exact ⟨fun ⟨_, hop, is, _⟩ => ⟨hop, is⟩, fun ⟨hop, is⟩ => ⟨_, hop, is, rfl⟩⟩
  | V6 a => cases remote with
    | V4 _ => cases family
    | V6 b =>
      have first := inv.record_hop6 at_.clean6 reads now (natBytes 16 (core.num.U128.from_be_bytes a).val)
        (core.num.U128.from_be_bytes b) (tos := 0)
      dsimp only
      rw [path_v6]
      split at first <;> rename_i is <;> rw [is]
      · exact ⟨fun _ => rfl, fun _ => ⟨_, first⟩⟩
      · exact ⟨fun has => (first has).elim, nofun⟩

/-- 0.0.0.0 goes, under the permission, to the limited broadcast address alone, which needs no router. -/
theorem reaches_everyone {bootstrap : fictionet_layer_udp.Bootstrap} (boots : UdpLayerRfc.bootSendOf bootstrap source remote = true) :
    reachesOf state source remote = true := by
  unfold UdpLayerRfc.bootSendOf at boots
  split at boots
  · rename_i destination
    obtain ⟨-, all⟩ := Bool.and_eq_true_iff.mp boots
    have everyone : limited4 (natBytes 4 (core.num.U32.from_be_bytes destination).val) = true := by
      rw [of_decide_eq_true all]; decide
    simp [reachesOf, IpAdmissionView.reaches4, direct4, everyone]
  · cases boots

/-- The last datagram's way is one that `reaches` finds too. -/
theorem reaches_of_way (reached : PublicReached p state m) (family : isV6 source = isV6 remote)
    (holds : udpStackHolds state.ifaceState.stack source = true)
    (way : udpWay state.ifaceState.stack source remote = ok true) : reachesOf state source remote = true := by
  obtain ⟨_, _, _, _, _, st, at_⟩ := reached.ipRel.1
  have inv := at_.inv.routed
  have reads := ip_reads state.ifaceState.stack.ip
  obtain ⟨went, run, way⟩ := Library.bind_ok_inv way
  cases went with
  | false => exact Library.ok_inj ((reached.reaches_eq _ _).symm.trans way)
  | true =>
    cases source with
    | V4 a => cases remote with
      | V6 _ => cases family
      | V4 b =>
        simp only [Stack.went, lift, Std.bind_ok] at run
        have has := (holdsSource_reads (source_held holds).2).resolve_left (by rw [went4_off run]; exact nofun)
        exact inv.went4_reaches reads run (Library.ok_inj (((inv.admission_reads reads).holds4_run _).symm.trans has)) _
    | V6 a => cases remote with
      | V4 _ => cases family
      | V6 b =>
        simp only [Stack.went, lift, Std.bind_ok] at run
        exact inv.went6_hop reads run reached.lower.ready.ipClock

#print axioms hop_iff_reaches
#print axioms reaches_of_way

end StackAccept
