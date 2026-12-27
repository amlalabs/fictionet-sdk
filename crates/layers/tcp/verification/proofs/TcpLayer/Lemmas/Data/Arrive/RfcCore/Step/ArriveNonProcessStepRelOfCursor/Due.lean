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
import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Timers.Waited
import TcpLayer.Lemmas.Late.AnsweredKept
import TcpLayer.Lemmas.Late.Window.Refused

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopFrameHost TcpLayerTopFrameHostDue TcpLayerTopDataKept TcpLayerTopDataRelOnTime TcpLayerTopDataRfc TcpLayerTopDataRfcRx

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArriveRfcCore

variable {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type}

/-- `DueInv` after a segment that the row does not take: it changes the row's clock, its flags and its persist timer,
and SND.NXT only for a SYN that is asked for again. -/
theorem arrive_nonProcess_step_due
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {ev : CallsEv Msg} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc inc' : Inc Msg} {x : Rx} {m : RecvMore} {nx : U64} {mode : conn.Ecn}
    (H : SlotStep deviceMtu mem laws s s' cs cs' l [ev] x.t at_ row row' init inc inc')
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hNB : NotBeforeInv deviceMtu mem laws s cs l) (hDue : DueInv deviceMtu mem laws s cs l)
    (hft : HasFourTuple row.state) (hnot_tw : row.state ≠ .TimeWait)
    (hact : IsNonProcessReply x.d.action)
    (cursor : (nx = row.send.next ∧ (x.d.action = .replyAck →
        passiveSynRetry inc.agreed inc.proto x = false ∧ row'.ack_owed = true)) ∨
      (nx = row.send.iss ∧ row.send.una = row.send.iss ∧ row'.owes = true ∧
        TcpLayerTopFrame.Fld.owed_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row'
          (TcpLayerTopFrame.Inc.appendOwn inc [.entry (.received x m)])))
    (hstate : row'.state = row.state)
    (hsend : row'.send = { row.send with next := nx })
    (hsendBuf : row'.send_buffer = row.send_buffer)
    (hagreed : row'.agreed = { row.agreed with ecn := mode })
    (hsettings : row'.settings = row.settings)
    (hscold : row'.send_cold = row.send_cold)
    (hretrans : row'.retrans = row.retrans) (hresend : row'.resend = row.resend)
    (hnow_ge : row.now.val ≤ row'.now.val)
    (hprobe_ans : row'.probe_answered = row.probe_answered)
    (htimers : { row'.timers with
      persist := row.timers.persist, idle := row.timers.idle, wake := row.timers.wake } = row.timers)
    (persisted : PersistWaited row row') (wakes : ∀ {clock : U64}, PersistWake clock row → PersistWake clock row')
    (hreset : row'.reset = row.reset)
    (hrtt : row'.rtt = row.rtt)
    (hecn_hold : row'.ecn.timer_hold = row.ecn.timer_hold)
    (hdef' : (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val))
    (howes_mono : row.owes = true → row'.owes = true)
    (hack_mono : row.ack_owed = true → row'.ack_owed = true)
    (hreply_owes : x.d.action = .replyAck → RowReadyOrDeferred row')
    (hdrop_ack : x.d.action = .dropSilent → row.state = .SynReceived →
      row.send.iss.val < row.send.max.val → row'.ack_owed = true → row.ack_owed = true)
    (hproto_inc' : inc'.proto = inc.proto ++ [.received x])
    (log : entries inc'.log = entries inc.log ++ [.received x m])
    (hmatch' : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ [ev]) (slotRecordId at_ row) row' inc')
    {matched : Prop} (wf' : ConnectedRowWfWith laws matched row') (started : Started row')
    (hnow' : row'.now.val = s'.clock.val) (time : s'.clock.val = x.t) :
    DueInv deviceMtu mem laws s' cs' (l ++ [ev]) := by
  have hs_next : row'.send.next = nx := by rw [hsend]
  have hs_una : row'.send.una = row.send.una := by rw [hsend]
  have hs_max : row'.send.max = row.send.max := by rw [hsend]
  have hs_iss : row'.send.iss = row.send.iss := by rw [hsend]
  have hs_fin : row'.send.fin = row.send.fin := by rw [hsend]
  have hsend0 : nx = row.send.next → row'.send = row.send := fun same => by rw [hsend, same]
  have hret : row'.timers.retransmit = row.timers.retransmit := by simpa using congrArg conn.Timers.retransmit htimers
  have hackAt : row'.timers.ack = row.timers.ack := by simpa using congrArg conn.Timers.ack htimers
  have hne := isNonProcessReply_ne_process hact
  have was : ActiveRowInc deviceMtu mem laws s cs l at_ row inc :=
    active_before H fun closed => by rw [closed] at hft; exact hft
  have ready : RowReadyOrDeferred row → RowReadyOrDeferred row' := Or.imp howes_mono fun put => by rw [hdef']; exact put
  have progress : RtoProgressClock row s.clock → RtoProgressClock row' s'.clock := fun old =>
    old.of_frame (congrArg (·.rto.val) hrtt).ge (hecn_hold.trans ·) H.clk_le
  have queued : QueuedOutputTimer row s.clock → QueuedOutputTimer row' s'.clock :=
    Or.imp (·.of_frame persisted.armed (hecn_hold.trans ·)) fun late => by have := H.clk_le; rw [hrtt]; omega
  have sent : sndState inc'.agreed inc'.proto = sndState inc.agreed inc.proto := by
    rw [H.agreed_eq, hproto_inc', sndState_snoc_nonProcess _ _ _ hne]
  exact due_after H hRows hDue
    { owed_conn_replies := fun _ how_ne => by
        rcases hact with hr | hd
        · exact .inl (hreply_owes hr)
        have owedKept : owedReplies inc'.agreed inc'.proto = owedReplies inc.agreed inc.proto := by
          rw [H.agreed_eq, hproto_inc', owedReplies_snoc_dropSilent _ _ _ hd]
        rcases hDue.owed_conn_replies at_ row inc was (owedKept ▸ how_ne) with now | held
        · exact .inl (ready now)
        rcases cursor with kept | rewound
        · have ackKept : row'.ack_owed = row.ack_owed := by
            rw [held.ack_clear]
            exact Bool.eq_false_iff.mpr fun flag =>
              absurd (hdrop_ack hd held.state_eq held.iss_lt_max flag) (by rw [held.ack_clear]; decide)
          exact .inr (held.frame H.clk_le owedKept hstate (hsend0 kept.1) (congrArg (·.first_syn_ack) hscold) ackKept
            hprobe_ans hretrans (congrArg (·.r2_ms) hsettings) hret (congrArg (·.rto) hrtt) (hecn_hold.trans ·))
        · exact .inl (.inl rewound.2.2.1)
      active_open_syn_due := fun _ opening unsent => by
        rcases cursor with kept | rewound
        · rw [hstate] at opening
          rw [hsend0 kept.1] at unsent ⊢
          rw [hret, hrtt]
          exact (hDue.active_open_syn_due at_ row inc was opening unsent).imp ready
            (.imp_right (.imp_right (·.trans (Nat.add_le_add_right H.clk_le _))))
        · exact .inl (.inl rewound.2.2.1)
      ack_deadline_armed := fun idx rx _ hidx hneeds hno_ack => by
        rw [H.agreed_eq, hproto_inc'] at hneeds hno_ack
        rw [hproto_inc'] at hidx
        have hlt : idx < inc.proto.length := by
          have := (List.getElem?_eq_some_iff.mp hidx).1
          rw [List.length_append, List.length_singleton] at this
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ this) with hlt | rfl
          · exact hlt
          · simp at hidx
            subst hidx
            unfold needsAck at hneeds
            rw [rx_taken_false_of_ne_process hne] at hneeds
            cases hneeds
        rw [getElem?_snoc_lt hlt] at hidx
        rw [take_snoc_of_le hlt.le] at hneeds hno_ack
        obtain ⟨h1, h2, h3, armed⟩ := hDue.ack_deadline_armed at_ row inc idx rx was hidx hneeds fun k tx hik hk =>
          hno_ack k tx hik (by rw [getElem?_snoc_lt (List.getElem?_eq_some_iff.mp hk).1]; exact hk)
        rw [hstate, hdef', recordId_eq H, hackAt]
        exact ⟨h1, h2, h3, armed.imp (.imp hack_mono howes_mono) (.imp_left (.imp hack_mono (.imp_right
          (.imp (ackDeferredBelow_mono fun _ => List.mem_append_left _) (·.trans H.clk_le)))))⟩
      unacked_rto_armed := fun t0 _ out => by
        rw [earliestOutstanding_congr sent] at out
        rw [hs_una, hs_max, hret]
        exact (hDue.unacked_rto_armed at_ row inc t0 was out).imp_right (.imp ready (.imp_right progress))
      unacked_retransmit_armed := fun _ flight => by
        rw [hs_una, hs_max] at flight
        rw [hret, hstate]
        exact (hDue.unacked_retransmit_armed at_ row inc was flight).imp_right (.imp_left progress)
      zwp_armed := fun edge _ shut text => by
        rcases cursor with kept | rewound
        · rw [peerAckWindow_congr sent] at shut
          rw [hsendBuf] at text
          rw [hsend0 kept.1, hret]
          exact (hDue.zwp_armed at_ row inc edge was shut text).imp
            (fun idle same => (idle same).imp ready (.imp persisted.armed (.imp_right progress)))
            (fun flight past => (flight past).imp ready (.imp_right progress))
        · exact ⟨fun _ => .inl (.inl rewound.2.2.1), fun _ => .inl (.inl rewound.2.2.1)⟩
      window_waits := fun _ => by
        have untaken : Untaken row row' nx :=
          { state := hstate, send := hsend, cursor := cursor.imp (·.1) fun rewound => ⟨rewound.1, rewound.2.1⟩
            buffer := hsendBuf, sendCold := hscold, retrans := hretrans, resend := hresend, retransmit := hret
            persist := persisted.le, wakes := wakes, rtt := hrtt, hold := hecn_hold, owes := howes_mono }
        have wf := hRows.slot_wf at_ row H.slot
        exact (hDue.window_waits at_ row inc was).of_untaken untaken H.match0 hmatch' hft hnot_tw wf wf' started
          ((wakes (hNB.persist_at_una at_ row inc was)).clock_mono (H.clk_le.trans hnow'.ge)) hdef'
          (hRows.syn_una_iss_sync at_ row H.slot hft).1 ((hDue.resend_kept at_ row inc was).stamps.come hft) hnow_ge
          H.agreed_eq log (hnow'.trans time).le
      fin_queued_progress := fun _ fin => by
        rw [hs_fin] at fin
        rw [hs_una, hs_max]
        exact (hDue.fin_queued_progress at_ row inc was fin).imp ready (.imp_right queued)
      fin_queued_ready := fun _ fin acked empty free => by
        rw [hs_fin] at fin
        rw [hs_una, hs_max] at acked
        exact (hDue.fin_queued_ready at_ row inc was fin acked (hsendBuf ▸ empty) (hecn_hold ▸ free)).imp ready
          fun shut => by rw [hsend]; exact shut
      text_kept := fun _ => (hDue.text_kept at_ row inc was).of_frame ready hs_iss hs_una hs_max
        (by rw [hsend]) (by rw [hsend]) (by rw [hsend]) (by rw [hsendBuf]) (by rw [hagreed]) (by rw [hagreed]) (by rw [hscold])
        (by rw [hscold]) (hecn_hold.trans ·) persisted.le (by rw [hstate]; exact id)
      resend_kept := fun _ => by
        have kept := hDue.resend_kept at_ row inc was
        have answered := TcpLayerLetGo.answered_kept log (by simp) fun y out => by
          rwa [H.agreed_eq, hproto_inc', sndState_snoc_nonProcess _ _ _ hne] at out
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
            due.imp ready fun held =>
              (held.frame send hprobe_ans hretrans (congrArg (·.r2_ms) hsettings)).mono H.clk_le
          refine .of_owed ⟨fun state atIss atNext sent => ?_, fun _ late => owed (kept.expiry (mt answered late))⟩
            back stamps
          rw [send] at atIss atNext sent
          exact owed (kept.synAck (hstate ▸ state) atIss atNext sent)
        · exact .of_ready (Or.inl rewound.2.2.1) back stamps
      unsent_progress := fun _ _ opened text idle => by
        rw [hstate] at opened
        rw [hs_una, hs_max] at idle
        exact (hDue.unsent_progress at_ row inc was hft opened (hsendBuf ▸ text) idle).imp ready queued
      pending_reset_tracked := fun pending => howes_mono (hDue.pending_reset_tracked at_ row H.slot (hreset ▸ pending)) }

end TcpLayerTopDataArriveRfcCore
