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

namespace TcpLayerTopHandshakeArriveIcmpNoReduce

variable {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type}

theorem arrive_icmp_path_mtu_no_reduce_due
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l es : List (CallsEv Msg)} {eff : U64} {at_ : Usize}
    {row : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {ow : Bool} {smss cmss pmss cwnd' : U64}
    (hdue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hne_cl : row.state ≠ .Closed)
    (hinc_last : (cs (slotRecordId at_ row)).getLast? = some inc)
    (hrm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hf_clk : s'.clock = eff)
    (hclk_le : s.clock.val ≤ eff.val)
    (how : row.owes = true → ow = true)
    (sizeOwes : smss.val < row.agreed.send_mss.val → ow = true)
    (hrep_owed_true : s.reports_owed = true → s'.reports_owed = true)
    (hinc'_agreed : inc'.agreed = inc.agreed)
    (hinc'_proto : inc'.proto = inc.proto)
    (waits : WindowWaits row inc'.agreed (entries inc'.log))
    (hno_obl' : NoPendingEndpointObligations tcpEndpointConfig inc'.agreed (entries inc'.log)
      inc'.start.isReopened (inc'.own.any Ev.isRebuilt))
    (hslot_cases : ∀ j rj, SlotSome mem s' j rj ↔
      (at_ = j ∧
        ({ row with
          owes := ow,
          incarnation.agreed := { row.agreed with send_mss := smss },
          incarnation.congestion := { row.congestion with mss := cmss, cwnd := cwnd' },
          incarnation.send_cold := { row.send_cold with path_mss := pmss } } : conn.Conn Bf Rn) = rj) ∨
      (j ≠ at_ ∧ SlotSome mem s j rj))
    (hact_cases : ∀ j rj c0, ActiveRowInc deviceMtu mem laws s' cs' (l ++ es) j rj c0 →
      (at_ = j ∧
        ({ row with
          owes := ow,
          incarnation.agreed := { row.agreed with send_mss := smss },
          incarnation.congestion := { row.congestion with mss := cmss, cwnd := cwnd' },
          incarnation.send_cold := { row.send_cold with path_mss := pmss } } : conn.Conn Bf Rn) = rj ∧
        inc' = c0) ∨
      (j ≠ at_ ∧ ActiveRowInc deviceMtu mem laws s cs l j rj c0)) :
    DueInv deviceMtu mem laws s' cs' (l ++ es) := by
  let row' : conn.Conn Bf Rn :=
    { row with
      owes := ow,
      incarnation.agreed := { row.agreed with send_mss := smss },
      incarnation.congestion := { row.congestion with mss := cmss, cwnd := cwnd' },
      incarnation.send_cold := { row.send_cold with path_mss := pmss } }
  exact
    { owed_conn_replies := fun j rj c0 ha hne => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rw [hinc'_agreed, hinc'_proto] at hne
          exact owedHeld_frame
            (hdue.owed_conn_replies at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hne)
            (fun ready => ready.imp how id)
            (by rw [hf_clk]; exact hclk_le) (by rw [hinc'_agreed, hinc'_proto])
            rfl rfl rfl rfl rfl rfl rfl rfl
        · exact owedHeld_mono (hdue.owed_conn_replies j rj c0 ha0 hne)
            (by rw [hf_clk]; exact hclk_le)
      active_open_syn_due := fun j rj c0 ha hss hnx => by
        rw [hf_clk]
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · dsimp only [row']
          exact (hdue.active_open_syn_due at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hss hnx).imp
            (fun ready => ready.imp how id)
            (fun arm => ⟨arm.1, arm.2.imp id (fun far => far.trans (Nat.add_le_add_right hclk_le _))⟩)
        · exact (hdue.active_open_syn_due j rj c0 ha0 hss hnx).imp id
            (fun arm => ⟨arm.1, arm.2.imp id (fun far => far.trans (Nat.add_le_add_right hclk_le _))⟩)
      ack_deadline_armed := fun j rj c0 idx rx ha hidx hna hno => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rw [hinc'_proto] at hidx hna hno
          rw [hinc'_agreed] at hna hno
          obtain ⟨a1, a2, a3, hdisj⟩ := hdue.ack_deadline_armed at_ row inc idx rx ⟨hslot, hne_cl, hinc_last, hrm⟩ hidx hna hno
          refine ⟨a1, a2, a3, ?_⟩
          rcases hdisj with ⟨ha1, ho1⟩ | ⟨d2a, d2b, hdef⟩ | d3
          · exact Or.inl ⟨ha1, how ho1⟩
          · exact Or.inr (Or.inl ⟨d2a, d2b, hdef.imp ackDeferredBelow_append_right (fun hle => by rw [hf_clk]; omega)⟩)
          · exact Or.inr (Or.inr d3)
        · obtain ⟨a1, a2, a3, hdisj⟩ := hdue.ack_deadline_armed j rj c0 idx rx ha0 hidx hna hno
          refine ⟨a1, a2, a3, ?_⟩
          rcases hdisj with d1 | ⟨d2a, d2b, hdef⟩ | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl ⟨d2a, d2b, hdef.imp ackDeferredBelow_append_right (fun hle => by rw [hf_clk]; omega)⟩)
          · exact Or.inr (Or.inr d3)
      unacked_rto_armed := fun j rj c0 t0 ha heo => by
        rw [hf_clk]
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rw [hinc'_agreed, hinc'_proto] at heo
          obtain ⟨hlt, hdisj⟩ := hdue.unacked_rto_armed at_ row inc t0 ⟨hslot, hne_cl, hinc_last, hrm⟩ heo
          dsimp only [row']
          exact ⟨hlt, hdisj.imp (fun h1 => h1.imp how id) (fun h2 => h2.imp id (fun hfar => hfar.clock_mono hclk_le))⟩
        · obtain ⟨hlt, hdisj⟩ := hdue.unacked_rto_armed j rj c0 t0 ha0 heo
          exact ⟨hlt, hdisj.imp id (fun h2 => h2.imp id (fun hfar => hfar.clock_mono hclk_le))⟩
      unacked_retransmit_armed := fun j rj c0 ha hlt => by
        rw [hf_clk]
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · have h0 := hdue.unacked_retransmit_armed at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hlt
          dsimp only [row']
          exact h0.imp id (fun h => h.imp (fun hfar => hfar.clock_mono hclk_le) id)
        · exact (hdue.unacked_retransmit_armed j rj c0 ha0 hlt).imp id
            (fun h => h.imp (fun hfar => hfar.clock_mono hclk_le) id)
      zwp_armed := fun j rj c0 b ha hpw hlen => by
        rw [hf_clk]
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rw [hinc'_agreed, hinc'_proto] at hpw
          obtain ⟨h1, h2⟩ := hdue.zwp_armed at_ row inc b ⟨hslot, hne_cl, hinc_last, hrm⟩ hpw hlen
          dsimp only [row']
          exact ⟨fun heq => (h1 heq).imp (fun h => h.imp how id) (fun h => h.imp id (fun arm =>
                    arm.imp id (fun hfar => hfar.clock_mono hclk_le))),
                 fun hlt => (h2 hlt).imp (fun h => h.imp how id) (fun h => h.imp id (fun hfar => hfar.clock_mono hclk_le))⟩
        · obtain ⟨h1, h2⟩ := hdue.zwp_armed j rj c0 b ha0 hpw hlen
          exact ⟨fun heq => (h1 heq).imp id (fun h => h.imp id (fun arm =>
                    arm.imp id (fun hfar => hfar.clock_mono hclk_le))),
                 fun hlt => (h2 hlt).imp id (fun h => h.imp id (fun hfar => hfar.clock_mono hclk_le))⟩
      window_waits := fun j rj c0 ha => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact waits.of_frame (·.imp how id)
        · exact hdue.window_waits j rj c0 ha0
      fin_queued_progress := fun j rj c0 ha hq => by
        rw [hf_clk]
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rcases hdue.fin_queued_progress at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hq with (ho | hcd) | d2 | d3 | d4
          · exact Or.inl (Or.inl (how ho))
          · exact Or.inl (Or.inr hcd)
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (Or.inl d3))
          · exact Or.inr (Or.inr (Or.inr (d4.trans (Nat.add_le_add_right hclk_le _))))
        · rcases hdue.fin_queued_progress j rj c0 ha0 hq with d1 | d2 | d3 | d4
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (Or.inl d3))
          · exact Or.inr (Or.inr (Or.inr (by omega)))
      fin_queued_ready := fun j rj c0 ha hq huna hbuf hfree => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rcases hdue.fin_queued_ready at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hq huna hbuf hfree with (ho | hc) | shut
          · exact .inl (Or.inl (how ho))
          · exact .inl (Or.inr hc)
          · exact .inr shut
        · exact hdue.fin_queued_ready j rj c0 ha0 hq huna hbuf hfree
      text_kept := fun j rj c0 ha => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · by_cases less : smss.val < row.agreed.send_mss.val
          · exact .of_ready (.inl (sizeOwes less))
          · exact (hdue.text_kept at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩).of_frame (fun d => d.imp how id)
              (mss := Nat.le_of_not_lt less)
        · exact hdue.text_kept j rj c0 ha0
      resend_kept := fun j rj c0 ha => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact (hdue.resend_kept at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩).of_frame (fun d => d.imp how id) (by rw [hf_clk]; exact hclk_le)
        · exact (hdue.resend_kept j rj c0 ha0).mono (by rw [hf_clk]; exact hclk_le)
      unsent_progress := fun j rj c0 ha hft0 hns hlen huna => by
        rw [hf_clk]
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rcases hdue.unsent_progress at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hft0 hns hlen huna with (ho | hcd) | d2 | d3
          · exact Or.inl (Or.inl (how ho))
          · exact Or.inl (Or.inr hcd)
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (d3.trans (Nat.add_le_add_right hclk_le _)))
        · rcases hdue.unsent_progress j rj c0 ha0 hft0 hns hlen huna with d1 | d2 | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (by omega))
      pending_reset_tracked := fun j rj hsj hnr => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact how (hdue.pending_reset_tracked at_ row hslot hnr)
        · exact hdue.pending_reset_tracked j rj hsj hnr
      pending_report_pullable := fun j rj c0 ha hnp => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact absurd hno_obl' hnp
        · obtain ⟨hp1, hp2⟩ := hdue.pending_report_pullable j rj c0 ha0 hnp
          exact ⟨hp1, hrep_owed_true hp2⟩ }

end TcpLayerTopHandshakeArriveIcmpNoReduce
