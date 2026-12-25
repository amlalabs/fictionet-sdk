import RfcFormTcpReading
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynAckHeldReads
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Data.Arrive.RfcCore.NonProcess
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Traces
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.RelOnTime
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Timers.Waited
import TcpLayer.Lemmas.Late.AnsweredKept

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopFrameHost TcpLayerTopDataKept TcpLayerTopDataRelOnTime TcpLayerTopDataRfc TcpLayerTopDataRfcRx

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArriveRfcCore

variable {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type}

theorem arrive_nonProcess_step_due
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {ev : CallsEv Msg} {now : U64}
    {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {inc inc' : Inc Msg} {x : Rx} {m : RecvMore} {nx : U64}
    (hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hft : HasFourTuple row.state)
    (hact : IsNonProcessReply x.d.action)
    (hne : x.d.action ≠ .process)
    (cursor : (nx = row.send.next ∧ (x.d.action = .replyAck →
        passiveSynRetry inc.agreed inc.proto x = false ∧ row'.ack_owed = true)) ∨
      (nx = row.send.iss ∧ row.send.una = row.send.iss ∧ row'.owes = true ∧
        TcpLayerTopFrame.Fld.owed_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row'
          (TcpLayerTopFrame.Inc.appendOwn inc [.entry (.received x m)])))
    (hs'_clk : s'.clock.val = max (callTime now) s.clock.val)
    (hs'_rep : s'.reports_owed = s.reports_owed)
    (hstate : row'.state = row.state)
    (hsend : row'.send = { row.send with next := nx })
    (hsendBuf : row'.send_buffer = row.send_buffer)
    (hagreed : row'.agreed = row.agreed)
    (hsettings : row'.settings = row.settings)
    (hscold : row'.send_cold = row.send_cold)
    (hretrans : row'.retrans = row.retrans) (hresend : row'.resend = row.resend)
    (hnow_ge : row.now.val ≤ row'.now.val)
    (hprobe_ans : row'.probe_answered = row.probe_answered)
    (htimers : { row'.timers with
      persist := row.timers.persist, idle := row.timers.idle, wake := row.timers.wake } = row.timers)
    (persisted : PersistWaited row row')
    (hreset : row'.reset = row.reset)
    (hrtt : row'.rtt = row.rtt)
    (hecn_hold : row'.ecn.timer_hold = row.ecn.timer_hold)
    (hdef' : (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val))
    (howes_mono : row.owes = true → row'.owes = true)
    (hack_mono : row.ack_owed = true → row'.ack_owed = true)
    (hreply_owes : x.d.action = .replyAck → RowReadyOrDeferred row')
    (hdrop_ack : x.d.action = .dropSilent → row.state = .SynReceived →
      row.send.iss.val < row.send.max.val → row'.ack_owed = true → row.ack_owed = true)
    (hslot_rel : ∀ i r0, SlotSome mem s' i r0 → (i = at_ ∧ r0 = row') ∨ (i ≠ at_ ∧ SlotSome mem s i r0))
    (hrec_id' : slotRecordId at_ row' = slotRecordId at_ row)
    (hinc'_agreed : inc'.agreed = inc.agreed)
    (hproto_inc' : inc'.proto = inc.proto ++ [.received x])
    (hent_inc' : entries inc'.log = entries inc.log ++ [.received x m])
    (hmatch' : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ [ev]) (slotRecordId at_ row) row' inc')
    (hact_to_old : ∀ i r0 inc0, ActiveRowInc deviceMtu mem laws s' cs' (l ++ [ev]) i r0 inc0 →
      (i = at_ ∧ r0 = row' ∧ inc0 = inc') ∨ (i ≠ at_ ∧ ActiveRowInc deviceMtu mem laws s cs l i r0 inc0))
    (hact0_at : ActiveRowInc deviceMtu mem laws s cs l at_ row inc)
    (waits : WindowWaits row' inc'.agreed (entries inc'.log)) :
    DueInv deviceMtu mem laws s' cs' (l ++ [ev]) := by
  have hs_next : row'.send.next = nx := by rw [hsend]
  have hs_una : row'.send.una = row.send.una := by rw [hsend]
  have hs_max : row'.send.max = row.send.max := by rw [hsend]
  have hs_iss : row'.send.iss = row.send.iss := by rw [hsend]
  have hs_fin : row'.send.fin = row.send.fin := by rw [hsend]
  have hsend0 : nx = row.send.next → row'.send = row.send := fun same => by rw [hsend, same]
  have hrow_rd_mono : RowReadyOrDeferred row → RowReadyOrDeferred row' := by
    intro h0; rcases h0 with ho | hd
    · exact Or.inl (howes_mono ho)
    · exact Or.inr (by rw [hdef']; exact hd)
  have hret : row'.timers.retransmit = row.timers.retransmit := by simpa using congrArg conn.Timers.retransmit htimers
  have hackAt : row'.timers.ack = row.timers.ack := by simpa using congrArg conn.Timers.ack htimers
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i r0 inc0 hact_i how_ne
    rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
    · subst i; subst r0; subst inc0
      rcases hact with hr | hd
      · exact Or.inl (hreply_owes hr)
      · have owedKept : owedReplies inc'.agreed inc'.proto = owedReplies inc.agreed inc.proto := by
          rw [hinc'_agreed, hproto_inc', owedReplies_snoc_dropSilent _ _ _ hd]
        rw [owedKept] at how_ne
        rcases hDue.owed_conn_replies at_ row inc hact0_at how_ne with ready | held
        · exact Or.inl (hrow_rd_mono ready)
        · rcases cursor with kept | rewound
          · have sendKept : row'.send = row.send := by rw [hsend, kept.1]
            have ackKept : row'.ack_owed = row.ack_owed := by
              rw [held.ack_clear]
              exact Bool.eq_false_iff.mpr (fun flag =>
                absurd (hdrop_ack hd held.state_eq held.iss_lt_max flag)
                  (by rw [held.ack_clear]; decide))
            exact Or.inr (held.frame (by rw [hs'_clk]; omega) owedKept hstate sendKept
              (congrArg (·.first_syn_ack) hscold) ackKept hprobe_ans hretrans
              (congrArg (·.r2_ms) hsettings) hret
              (congrArg (·.rto) hrtt) (fun held => hecn_hold.trans held))
          · exact Or.inl (Or.inl rewound.2.2.1)
    · exact owedHeld_mono (hDue.owed_conn_replies i r0 inc0 hact0 how_ne)
        (by rw [hs'_clk]; omega)
  · intro i r0 inc0 hact_i hss_i
    rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
    · subst i; subst r0; subst inc0
      intro hmax_eq
      rcases cursor with kept | rewound
      swap
      · exact Or.inl (Or.inl rewound.2.2.1)
      rcases hDue.active_open_syn_due at_ row inc hact0_at (hstate ▸ hss_i)
          (kept.1.symm.trans (hs_next.symm.trans (hmax_eq.trans hs_iss))) with
        hrd | ⟨hlt, hrt | hsat⟩
      · exact Or.inl (hrow_rd_mono hrd)
      · exact Or.inr ⟨by rw [hsend]; exact hlt, Or.inl (by rw [hret]; exact hrt)⟩
      · exact Or.inr ⟨by rw [hsend]; exact hlt, Or.inr (by rw [hrtt, hs'_clk]; omega)⟩
    · exact fun hnx => (hDue.active_open_syn_due i r0 inc0 hact0 hss_i hnx).imp id (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => by rw [hs'_clk]; omega)⟩)
  · intro i r0 inc0 idx rx hact_i hidx hneeds hno_ack
    rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
    · subst i; subst r0; subst inc0
      rw [hproto_inc'] at hidx
      have hle_idx : idx ≤ inc.proto.length := by
        have := (List.getElem?_eq_some_iff.mp hidx).1; simp at this; omega
      rcases Nat.lt_or_eq_of_le hle_idx with hlt | heq
      · rw [getElem?_snoc_lt hlt] at hidx
        rw [hinc'_agreed, hproto_inc', take_snoc_of_le (Nat.le_of_lt hlt)] at hneeds
        have hno_ack0 : ∀ k tx, idx < k → inc.proto[k]? = some (.sent tx) →
            acksRx inc.agreed (inc.proto.take idx) rx tx = false := by
          intro k tx hik hk
          have hklt : k < inc.proto.length := (List.getElem?_eq_some_iff.mp hk).1
          have := hno_ack k tx hik (by rw [hproto_inc', getElem?_snoc_lt hklt]; exact hk)
          rwa [hinc'_agreed, hproto_inc', take_snoc_of_le (Nat.le_of_lt hlt)] at this
        obtain ⟨h1, h2, h3, hdisj⟩ := hDue.ack_deadline_armed at_ row inc idx rx hact0_at hidx hneeds hno_ack0
        refine ⟨by rw [hstate]; exact h1, by rw [hstate]; exact h2, by rw [hstate]; exact h3, ?_⟩
        rcases hdisj with ⟨ha, ho⟩ | ⟨ha, hdef, hsub⟩ | ⟨ht_ne, ht_lt⟩
        · exact Or.inl ⟨hack_mono ha, howes_mono ho⟩
        · refine Or.inr (Or.inl ⟨hack_mono ha, by rw [hdef']; exact hdef, ?_⟩)
          rcases hsub with hdb | hle_c
          · exact Or.inl (by rw [hrec_id']; exact ackDeferredBelow_mono (fun _ h0 => List.mem_append_left _ h0) hdb)
          · exact Or.inr (Nat.le_trans hle_c (by rw [hs'_clk]; omega))
        · exact Or.inr (Or.inr ⟨by rw [hackAt]; exact ht_ne, by rw [hackAt]; exact ht_lt⟩)
      · subst heq; simp at hidx; subst hidx
        unfold needsAck at hneeds
        rw [rx_taken_false_of_ne_process hne] at hneeds; cases hneeds
    · obtain ⟨h1, h2, h3, hdisj⟩ := hDue.ack_deadline_armed i r0 inc0 idx rx hact0 hidx hneeds hno_ack
      refine ⟨h1, h2, h3, ?_⟩
      rcases hdisj with h1' | ⟨ha, hdef, hsub⟩ | h3'
      · exact Or.inl h1'
      · refine Or.inr (Or.inl ⟨ha, hdef, ?_⟩)
        rcases hsub with hdb | hle_c
        · exact Or.inl (ackDeferredBelow_mono (fun _ h0 => List.mem_append_left _ h0) hdb)
        · exact Or.inr (Nat.le_trans hle_c (by rw [hs'_clk]; omega))
      · exact Or.inr (Or.inr h3')
  · intro i r0 inc0 t0 hact_i heo
    rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
    · subst i; subst r0; subst inc0
      have heo0 : earliestOutstanding inc.agreed inc.proto = some t0 := by
        unfold earliestOutstanding at heo ⊢
        rw [hinc'_agreed, hproto_inc', sndState_snoc_nonProcess _ _ _ hne] at heo; exact heo
      obtain ⟨hlt, hdisj⟩ := hDue.unacked_rto_armed at_ row inc t0 hact0_at heo0
      refine ⟨by rw [hsend]; exact hlt, ?_⟩
      rcases hdisj with hrd | hrt | hsat
      · exact Or.inl (hrow_rd_mono hrd)
      · exact Or.inr (Or.inl (by rw [hret]; exact hrt))
      · exact Or.inr (Or.inr (hsat.of_frame
          (Nat.le_of_eq (congrArg (fun r => r.rto.val) hrtt.symm))
          (fun h => hecn_hold.trans h) (by rw [hs'_clk]; omega)))
    · obtain ⟨hlt, hdisj⟩ := hDue.unacked_rto_armed i r0 inc0 t0 hact0 heo
      refine ⟨hlt, ?_⟩
      rcases hdisj with hrd | hrt | hsat
      · exact Or.inl hrd
      · exact Or.inr (Or.inl hrt)
      · exact Or.inr (Or.inr (hsat.clock_mono (by rw [hs'_clk]; omega)))
  · intro i r0 inc0 hact_i hlt
    rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
    · subst i; subst r0; subst inc0
      have hlt0 : row.send.una.val < row.send.max.val := by rw [← hs_una, ← hs_max]; exact hlt
      rcases hDue.unacked_retransmit_armed at_ row inc hact0_at hlt0 with hrt | hsat | hl
      · exact Or.inl (by rw [hret]; exact hrt)
      · exact Or.inr (Or.inl (hsat.of_frame
          (Nat.le_of_eq (congrArg (fun r => r.rto.val) hrtt.symm))
          (fun h => hecn_hold.trans h) (by rw [hs'_clk]; omega)))
      · exact Or.inr (Or.inr (by rw [hstate]; exact hl))
    · exact (hDue.unacked_retransmit_armed i r0 inc0 hact0 hlt).imp_right
        (fun h => h.imp_left (fun hsat => hsat.clock_mono (by rw [hs'_clk]; omega)))
  · intro i r0 inc0 b0 hact_i hpw hbuf
    rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
    · subst i; subst r0; subst inc0
      have hpw0 : peerAckWindow inc.agreed inc.proto = some (b0, 0) := by
        unfold peerAckWindow at hpw ⊢
        rw [hinc'_agreed, hproto_inc', sndState_snoc_nonProcess _ _ _ hne] at hpw; exact hpw
      obtain ⟨hz1, hz2⟩ := hDue.zwp_armed at_ row inc b0 hact0_at hpw0 (by rw [← hsendBuf]; exact hbuf)
      rcases cursor with kept | rewound
      swap
      · exact ⟨fun _ => Or.inl (Or.inl rewound.2.2.1), fun _ => Or.inl (Or.inl rewound.2.2.1)⟩
      rw [hsend0 kept.1, hret]
      refine ⟨fun heq => ?_, fun hlt => ?_⟩
      · rcases hz1 heq with hrd | hp | hrt_zwp | hsat
        · exact Or.inl (hrow_rd_mono hrd)
        · exact Or.inr (Or.inl (persisted.armed hp))
        · exact Or.inr (Or.inr (Or.inl hrt_zwp))
        · exact Or.inr (Or.inr (Or.inr (hsat.of_frame
            (Nat.le_of_eq (congrArg (fun r => r.rto.val) hrtt.symm))
            (fun h => hecn_hold.trans h) (by rw [hs'_clk]; omega))))
      · rcases hz2 hlt with hrd | hrt | hsat
        · exact Or.inl (hrow_rd_mono hrd)
        · exact Or.inr (Or.inl hrt)
        · exact Or.inr (Or.inr (hsat.of_frame
            (Nat.le_of_eq (congrArg (fun r => r.rto.val) hrtt.symm))
            (fun h => hecn_hold.trans h) (by rw [hs'_clk]; omega)))
    · obtain ⟨hz1, hz2⟩ := hDue.zwp_armed i r0 inc0 b0 hact0 hpw hbuf
      refine ⟨fun heq => ?_, fun hlt => ?_⟩
      · rcases hz1 heq with hrd | hp | hrt_zwp | hsat
        · exact Or.inl hrd
        · exact Or.inr (Or.inl hp)
        · exact Or.inr (Or.inr (Or.inl hrt_zwp))
        · exact Or.inr (Or.inr (Or.inr (hsat.clock_mono (by rw [hs'_clk]; omega))))
      · rcases hz2 hlt with hrd | hrt | hsat
        · exact Or.inl hrd
        · exact Or.inr (Or.inl hrt)
        · exact Or.inr (Or.inr (hsat.clock_mono (by rw [hs'_clk]; omega)))
  · intro i r0 inc0 hact_i
    rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
    · subst i; subst r0; subst inc0; exact waits
    · exact hDue.window_waits i r0 inc0 hact0
  · intro i r0 inc0 hact_i hfin
    rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
    · subst i; subst r0; subst inc0
      rcases hDue.fin_queued_progress at_ row inc hact0_at (hs_fin.symm.trans hfin) with hrd | hbuf | hp | hsat
      · exact Or.inl (hrow_rd_mono hrd)
      · exact Or.inr (Or.inl (by rw [hsend]; exact hbuf))
      · exact Or.inr (Or.inr (Or.inl (hp.of_frame persisted.armed (fun held => hecn_hold.trans held))))
      · exact Or.inr (Or.inr (Or.inr (by rw [hrtt, hs'_clk]; omega)))
    · rcases hDue.fin_queued_progress i r0 inc0 hact0 hfin with a | b | c | d
      · exact Or.inl a
      · exact Or.inr (Or.inl b)
      · exact Or.inr (Or.inr (Or.inl c))
      · exact Or.inr (Or.inr (Or.inr (by rw [hs'_clk]; omega)))
  · intro i r0 inc0 hact_i hfin huna hlen hfree
    rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
    · subst i; subst r0; subst inc0
      exact (hDue.fin_queued_ready at_ row inc hact0_at
        (hs_fin.symm.trans hfin) (hs_una.symm.trans (huna.trans hs_max)) (hsendBuf ▸ hlen)
        (hecn_hold ▸ hfree)).imp hrow_rd_mono (fun shut => by rw [hsend]; exact shut)
    · exact hDue.fin_queued_ready i r0 inc0 hact0 hfin huna hlen hfree
  · intro i r0 inc0 hact_i
    rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
    · subst i; subst r0; subst inc0
      exact (hDue.text_kept at_ row inc hact0_at).of_frame hrow_rd_mono (by rw [hsend]) hs_una hs_max
        (by rw [hsend]) (by rw [hsend]) (by rw [hsend]) (by rw [hsendBuf]) (by rw [hagreed]) (by rw [hagreed]) (by rw [hscold])
        (by rw [hscold]) (fun held => hecn_hold.trans held) persisted.le (by rw [hstate]; exact id)
    · exact hDue.text_kept i r0 inc0 hact0
  · intro i r0 inc0 hact_i
    rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
    · subst i; subst r0; subst inc0
      have kept := hDue.resend_kept at_ row inc hact0_at
      have answered := TcpLayerLetGo.answered_kept hent_inc' (by simp) fun y out => by
        rwa [hinc'_agreed, hproto_inc', sndState_snoc_nonProcess _ _ _ hne] at out
      have probe : TcpLayerTopInv.ProbeOwed row → TcpLayerTopInv.ProbeOwed row' := by
        unfold TcpLayerTopInv.ProbeOwed
        rw [hsend, hretrans, hresend, hsendBuf]
        exact id
      have stamps : TcpLayerTopInv.StampsBehind row' := by
        refine ⟨fun _ => ?_, fun flight runs => ?_⟩
        · rw [hscold]
          exact (kept.stamps.come hft).trans hnow_ge
        · rw [hs_una, hs_max] at flight
          rw [hret] at runs ⊢
          rw [hscold]
          exact kept.stamps.over flight runs
      have back : RetransmittedOnExpiry inc'.agreed (entries inc'.log) ∨ TcpLayerTopInv.Rewound row' :=
        kept.back.imp answered fun back =>
          { next := by
              rw [hs_next, hs_una]
              exact cursor.elim (·.1.trans back.next) fun rewound => rewound.1.trans rewound.2.1.symm
            out := by rw [hs_una, hs_max]; exact back.out
            rxt := by rw [hscold, hs_una]; exact back.rxt
            stamps := by rw [hscold]; exact back.stamps.trans_le hnow_ge
            probe := probe back.probe }
      rcases cursor with same | rewound
      · have send := hsend0 same.1
        have owed (due : RowReadyOrDeferred row ∨ TcpLayerTopStreamResendGate.R2Blocked row s.clock) :
            RowReadyOrDeferred row' ∨ TcpLayerTopStreamResendGate.R2Blocked row' s'.clock :=
          due.imp hrow_rd_mono fun held =>
            (held.frame send hprobe_ans hretrans (congrArg (·.r2_ms) hsettings)).mono (by rw [hs'_clk]; omega)
        refine .of_owed ⟨fun state atIss atNext sent => ?_, fun _ late => owed (kept.expiry (mt answered late))⟩
          back stamps
        rw [send] at atIss atNext sent
        exact owed (kept.synAck (hstate ▸ state) atIss atNext sent)
      · exact .of_ready (Or.inl rewound.2.2.1) back stamps
    · exact (hDue.resend_kept i r0 inc0 hact0).mono (by rw [hs'_clk]; omega)
  · intro i r0 inc0 hact_i hft_i hne_ss hpos heq
    rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
    · subst i; subst r0; subst inc0
      rcases hDue.unsent_progress at_ row inc hact0_at hft (hstate ▸ hne_ss) (hsendBuf ▸ hpos) (hs_una.symm.trans (heq.trans hs_max)) with hrd | hp | hsat
      · exact Or.inl (hrow_rd_mono hrd)
      · exact Or.inr (Or.inl (hp.of_frame persisted.armed (fun held => hecn_hold.trans held)))
      · exact Or.inr (Or.inr (by rw [hrtt, hs'_clk]; omega))
    · rcases hDue.unsent_progress i r0 inc0 hact0 hft_i hne_ss hpos heq with a | b | c
      · exact Or.inl a
      · exact Or.inr (Or.inl b)
      · exact Or.inr (Or.inr (by rw [hs'_clk]; omega))
  · intro i r0 hs' hrst_ne
    rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
    · subst i; subst r0
      exact howes_mono (hDue.pending_reset_tracked at_ row hslot (by rw [← hreset]; exact hrst_ne))
    · exact hDue.pending_reset_tracked i r0 hs hrst_ne
  · intro i r0 inc0 hact_i hnot_np
    rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
    · subst i; subst r0; subst inc0; exact absurd hmatch'.no_pending_obl hnot_np
    · obtain ⟨h1, h2⟩ := hDue.pending_report_pullable i r0 inc0 hact0 hnot_np
      exact ⟨h1, by rw [hs'_rep]; exact h2⟩

end TcpLayerTopDataArriveRfcCore
