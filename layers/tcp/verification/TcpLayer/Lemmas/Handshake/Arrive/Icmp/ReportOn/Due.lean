import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Recoverable.Recoverable

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRecoverable

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveIcmp

variable {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type}

theorem arrive_icmp_report_on_due
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l es : List (CallsEv Msg)} {eff : U64} {at_ : Usize}
    {row : conn.Conn Bf Rn} {msg : fictionet_interface_datagrams.IcmpMessage} {v6 : Bool}
    {inc inc' : Inc Msg}
    (hdue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hne_cl : row.state ≠ .Closed)
    (hinc_last : (cs (slotRecordId at_ row)).getLast? = some inc)
    (hrm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hf_clk : s'.clock = eff)
    (hclk_le : s.clock.val ≤ eff.val)
    (hinc'_agreed : inc'.agreed = inc.agreed)
    (hinc'_proto : inc'.proto = inc.proto)
    (answered : RetransmittedOnExpiry inc.agreed (entries inc.log) →
      RetransmittedOnExpiry inc'.agreed (entries inc'.log))
    (waits : WindowWaits row inc'.agreed (entries inc'.log))
    (hslot_cases : ∀ j rj, SlotSome mem s' j rj ↔
      (at_ = j ∧
        ({ row with
          changed := true, incarnation.soft_error := some msg,
          reports := { row.reports with
            icmp := { active := true, ipv6 := v6, kind := msg.kind, code := msg.code },
            pending := true } } : conn.Conn Bf Rn) = rj) ∨
      (j ≠ at_ ∧ SlotSome mem s j rj))
    (hact_cases : ∀ j rj c0, ActiveRowInc deviceMtu mem laws s' cs' (l ++ es) j rj c0 →
      (at_ = j ∧
        ({ row with
          changed := true, incarnation.soft_error := some msg,
          reports := { row.reports with
            icmp := { active := true, ipv6 := v6, kind := msg.kind, code := msg.code },
            pending := true } } : conn.Conn Bf Rn) = rj ∧
        inc' = c0) ∨
      (j ≠ at_ ∧ ActiveRowInc deviceMtu mem laws s cs l j rj c0)) :
    DueInv deviceMtu mem laws s' cs' (l ++ es) := by
  let row' : conn.Conn Bf Rn :=
    { row with
      changed := true, incarnation.soft_error := some msg,
      reports := { row.reports with
        icmp := { active := true, ipv6 := v6, kind := msg.kind, code := msg.code },
        pending := true } }
  exact
    TcpLayerTopFrameHostDue.due_after_rows (by rw [hf_clk]; exact hclk_le) (fun _ _ => List.mem_append_left _) hdue
      (fun j rj c0 ha => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact .inl (TcpLayerTopFrameHostDue.changedDue_of_frame hdue hslot (fun _ => ⟨hslot, hne_cl, hinc_last, hrm⟩) (by rw [hf_clk]; exact hclk_le)
              (fun _ _ => List.mem_append_left _) (fun _ => waits.of_frame id)
              (fun _ => (hdue.resend_kept at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩).of_frame id (by rw [hf_clk]; exact hclk_le)
                (answered := answered)) (by rw [hinc'_agreed, hinc'_proto])
              (by rw [hinc'_agreed, hinc'_proto]) (.of_same hinc'_agreed hinc'_proto))
        · exact .inr ha0)
      (fun j rj hsj hnr => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hdue.pending_reset_tracked at_ row hslot hnr
        · exact hdue.pending_reset_tracked j rj hsj hnr)

end TcpLayerTopHandshakeArriveIcmp
