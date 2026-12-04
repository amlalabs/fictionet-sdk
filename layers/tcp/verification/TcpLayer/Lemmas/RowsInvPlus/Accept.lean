import TcpLayer.Lemmas.Row.Reads
import TcpLayer.Lemmas.Handshake.Conn.Ops
import TcpLayer.Lemmas.Row.Reads.Awaited
/-! # The unsent SYN-RECEIVED reads where a row becomes SYN-RECEIVED

`RowReads.unsent_wnd` and `unsent_crossing` read a SYN-RECEIVED row that has not
sent its SYN,ACK (`SND.MAX = ISS`). The rows that start so:

* `accept_syn` (LISTEN and the TIME-WAIT reopen both run it, arrive.rs):
  `start_sending` clears the cold send fields (`SendCold::EMPTY`, no awaited crossing), and
  `offer_syn_window` offers `RCV.NXT + min(room, 65535)` (RFC 7323 section 2.2:
  the window of a SYN is never scaled) — `accept_syn_unsent`;
* the TIME-WAIT reopen (`reopen_from_time_wait`: `accept_syn` on an empty
  incarnation, then the saved timestamp offset) — `reopen_unsent`.

It also gives the producers of `SynSentFresh.our_syn` (`OurSynIss`: our first
initial SYN carries the ISS, its copies span at most SND.MAX - ISS): before any
SYN (`ourSynIss_of_noInitialSyn`, OPEN), at the first SYN (`ourSynIss_snoc_firstSyn`)
and at a retransmitted SYN (`ourSynIss_snoc_resent`); and `awaited_syns` at the
SYN-SENT crossing from `SynSentFresh` (`awaitedSyns_of_crossing_fresh`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopRowReads

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusAccept

/-- The two unsent reads from the row facts: a window edge within 65535 of `RCV.NXT`
and the crossing marker of `SendCold::EMPTY`. -/
theorem unsent_of_empty {Bf Rn : Type} {row : conn.Conn Bf Rn}
    (edge : row.recv.edge.val ≤ row.recv.next.val + 65535)
    (marker : row.incarnation.send_cold.crossing = conn.SendCold.EMPTY.crossing) :
    UnsentWnd row ∧ UnsentCrossing row :=
  unsent_of_fields (by omega) (by rw [marker]; simp [conn.SendCold.EMPTY])

/-- **The LISTEN accept.** The row `accept_syn` makes has the two unsent reads. -/
theorem accept_syn_unsent {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM)
    (c c' : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (ends : conn.Ends) (now : U64)
    (run : user.Conn.accept_syn bR bM eR eM c mss ws sack_perm seg ends now = ok c') :
    UnsentWnd c' ∧ UnsentCrossing c' := by
  obtain ⟨actual, ⟨selected, -⟩, edge, cold, -⟩ :=
    TcpLayerTopHandshakeConnOps.accept_syn_full_spec bR bM eR eM lw c mss ws sack_perm seg ends now
  rw [run] at selected
  have same : c' = actual := Result.ok_injective selected
  rw [← same] at edge cold
  change c'.incarnation.send_cold = conn.SendCold.EMPTY at cold
  exact unsent_of_empty edge (by rw [cold])

/-- The accepted row with another timestamp offset (the LISTEN accept restores the
listener's) keeps the two unsent reads. -/
theorem unsent_of_tsOffset {Bf Rn : Type} {row : conn.Conn Bf Rn} (x : U32)
    (h : UnsentWnd row ∧ UnsentCrossing row) :
    UnsentWnd ({ row with incarnation.send_cold := { row.send_cold with ts_offset := x } } :
        conn.Conn Bf Rn) ∧
      UnsentCrossing ({ row with incarnation.send_cold := { row.send_cold with ts_offset := x } } :
        conn.Conn Bf Rn) :=
  ⟨unsentWnd_of_same h.1 rfl rfl rfl rfl, unsentCrossing_of_same h.2 rfl rfl rfl⟩

/-- **The TIME-WAIT reopen.** The row `reopen_from_time_wait` makes has the two
unsent reads: `accept_syn`'s row with the saved timestamp offset, the active open
marker, the saved incarnation and a refreshed cold mask. -/
theorem reopen_unsent {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM)
    (c c' : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : arrive.Seg) (ends : conn.Ends) (now : U64)
    (run : arrive.Conn.reopen_from_time_wait bR bM eR eM c decoded seg ends now = ok c') :
    UnsentWnd c' ∧ UnsentCrossing c' := by
  unfold arrive.Conn.reopen_from_time_wait at run
  obtain ⟨fresh, -, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  obtain ⟨row1, accepted, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  obtain ⟨actual, ⟨selected, -⟩, edge, cold, -⟩ :=
    TcpLayerTopHandshakeConnOps.accept_syn_full_spec bR bM eR eM lw { c with incarnation := fresh, recovery_exit := none }
      decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted seg ends now
  rw [accepted] at selected
  have same : row1 = actual := Result.ok_injective selected
  rw [← same] at edge cold
  change row1.incarnation.send_cold = conn.SendCold.EMPTY at cold
  obtain ⟨mask, refreshed, -⟩ := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_spec bR bM eR eM _
  rw [refreshed] at run
  have final := Result.ok_injective run
  rw [← final]
  exact unsent_of_empty edge (by
    show row1.incarnation.send_cold.crossing = _
    rw [cold])

/-! ## `OurSynIss` at OPEN, the first SYN and a retransmitted SYN -/

section ourSyn
variable {Bf Rn : Type}

private theorem txs_snoc_sent (p : List Event) (t : Tx) : txs (p ++ [.sent t]) = txs p ++ [t] := by
  rw [TcpLayerTopRowReadsAwaited.txs_append]; simp [txs, Event.tx?]

/-- A log with no initial SYN of ours (OPEN's) has `OurSynIss` for any row. -/
theorem ourSynIss_of_noInitialSyn {row : conn.Conn Bf Rn} {p : List Event}
    (h : ∀ t ∈ txs p, t.seg.isInitialSyn = false) : OurSynIss row p := by
  intro ours found
  have hnone : (txs p).find? (·.seg.isInitialSyn) = none := by
    rw [List.find?_eq_none]
    intro t ht
    simp [h t ht]
  rw [hnone] at found
  cases found

/-- **The first SYN** (`plan_row` seats the ISS and the SYN goes with it): a log with no
SYN of ours gains an initial SYN `t` with the row's ISS whose span fits SND.MAX - ISS. -/
theorem ourSynIss_snoc_firstSyn {row : conn.Conn Bf Rn} {p : List Event} {t : Tx}
    (noSyn : ∀ u ∈ txs p, u.seg.isSyn = false) (init : t.seg.isInitialSyn = true)
    (seqIss : t.seg.header.seq = UInt32.ofNat row.send.iss.val)
    (len : t.seg.segLen ≤ row.send.max.val - row.send.iss.val) :
    OurSynIss row (p ++ [.sent t]) := by
  have hsyn : t.seg.isSyn = true := by
    unfold Segment.isInitialSyn at init
    unfold Segment.isSyn
    simp only [Bool.and_eq_true] at init
    exact init.1
  have hnone : (txs p).find? (·.seg.isInitialSyn) = none := by
    rw [List.find?_eq_none]
    intro u hu
    have hs := noSyn u hu
    unfold Segment.isSyn at hs
    simp [Segment.isInitialSyn, hs]
  have hfilter : ∀ s : UInt32,
      (txs p).filter (fun u => u.seg.isSyn && u.seg.header.seq == s) = [] := by
    intro s
    rw [List.filter_eq_nil_iff]
    intro u hu
    simp [noSyn u hu]
  intro ours found
  rw [txs_snoc_sent, List.find?_append, hnone, Option.none_or] at found
  have ht : ([t] : List Tx).find? (·.seg.isInitialSyn) = some t := by simp [init]
  rw [ht] at found
  have hto : t = ours := Option.some.inj found
  rw [← hto]
  refine ⟨seqIss, ?_⟩
  rw [txs_snoc_sent, List.filter_append, hfilter, List.nil_append]
  have hf : [t].filter (fun u => u.seg.isSyn && u.seg.header.seq == t.seg.header.seq) =
      [t] := by
    simp [hsyn]
  rw [hf, List.foldl_cons, List.foldl_nil]
  exact Nat.max_le.mpr ⟨Nat.zero_le _, len⟩

/-- **A retransmitted SYN** (the first SYN already went): a SYN `t` whose span fits
SND.MAX - ISS when it carries the ISS keeps `OurSynIss`; the ISS is kept and SND.MAX
does not move back. -/
theorem ourSynIss_snoc_resent {row row' : conn.Conn Bf Rn} {p : List Event} {t : Tx}
    (old : OurSynIss row p) (first : ∃ o, (txs p).find? (·.seg.isInitialSyn) = some o)
    (iss : row'.send.iss = row.send.iss) (smax : row.send.max.val ≤ row'.send.max.val)
    (len : t.seg.isSyn = true → t.seg.header.seq = UInt32.ofNat row.send.iss.val →
      t.seg.segLen ≤ row'.send.max.val - row'.send.iss.val) :
    OurSynIss row' (p ++ [.sent t]) := by
  obtain ⟨o, ho⟩ := first
  intro ours found
  rw [txs_snoc_sent, List.find?_append, ho] at found
  have same : some o = some ours := found
  have hoo : o = ours := Option.some.inj same
  rw [← hoo]
  obtain ⟨hseq, hfold⟩ := old o ho
  refine ⟨by rw [iss]; exact hseq, ?_⟩
  rw [txs_snoc_sent, List.filter_append, List.foldl_append, iss]
  rw [iss] at len
  have hle : row.send.max.val - row.send.iss.val ≤ row'.send.max.val - row.send.iss.val := by omega
  by_cases hin : (t.seg.isSyn && t.seg.header.seq == o.seg.header.seq) = true
  · have hf : [t].filter (fun u => u.seg.isSyn && u.seg.header.seq == o.seg.header.seq) = [t] := by
      simp only [List.filter_cons, hin, ↓reduceIte, List.filter_nil]
    rw [hf, List.foldl_cons, List.foldl_nil]
    rw [Bool.and_eq_true, beq_iff_eq] at hin
    exact Nat.max_le.mpr ⟨Nat.le_trans hfold hle, len hin.1 (hin.2.trans hseq)⟩
  · have hf : [t].filter (fun u => u.seg.isSyn && u.seg.header.seq == o.seg.header.seq) = [] := by
      simp only [List.filter_cons, hin, Bool.false_eq_true, ↓reduceIte, List.filter_nil]
    rw [hf, List.foldl_nil]
    exact Nat.le_trans hfold hle

/-- `awaitedSyns_of_crossing` with its `OurSynIss` premise from the SYN-SENT row's
`SynSentFresh` (`our_syn`). -/
theorem awaitedSyns_of_crossing_fresh {row after : conn.Conn Bf Rn} {inc inc' : Inc Msg} {x : Rx}
    {sg : arrive.Seg}
    (hnp : TcpLayerTopHandshakeSynSentAgreedBase.NoProc inc.proto)
    (hproto : inc'.proto = inc.proto ++ [.received x])
    (hact : x.d.action = .process) (hinit : x.seg.isInitialSyn = true)
    (hseq : x.seg.header.seq = UInt32.ofNat sg.seq.val)
    (hirs : after.incarnation.recv.irs.val = seq.CYCLE.val + sg.seq.val)
    (hiss : after.incarnation.send.iss = row.incarnation.send.iss)
    (hmax : after.incarnation.send.max = row.incarnation.send.max)
    (fresh : SynSentFresh row inc) : AwaitedSyns after inc' :=
  TcpLayerTopRowReadsAwaited.awaitedSyns_of_crossing hnp hproto hact hinit hseq hirs hiss hmax
    fresh.our_syn

/-- **`SynSentFresh` at OPEN** (`user.Conn.open_active`, RFC 9293 section 3.10.1): the
row OPEN leaves against its record's first log, whose protocol log is empty. The row
facts are what `open_active` sets (`TcpLayerTopHandshakeConnOps.open_active_full_spec`,
`open_active_ecn_spec`, `TcpLayerTopHandshakeOpen.open_active_extra_spec`, and the cold
send and receive fields `start_sending` clears). -/
theorem synSentFresh_of_open {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (proto : inc.proto = [])
    (ack : row.timers.ack = seq.FAR) (unacked : row.recv.unacknowledged = 0#u8)
    (urgent : row.recv_cold.urgent_signaled = false) (earlyFin : row.recv_cold.early_fin = seq.FAR)
    (tsBytes : row.send_cold.ts_bytes.val = 0) (tsAt : row.send_cold.ts_bytes_at = row.now)
    (prevLoss : row.send_cold.prev_loss_end = 0#u64) (ecnState : row.ecn = conn.EcnState.OFF)
    (stamps : row.agreed.stamps = .Off) (probeSince : row.retrans.probe_since = seq.FAR)
    (agreedEcn : row.agreed.ecn = .Off) (opened : row.opened = .Active)
    (recover : row.congestion.recover = row.send.iss) (unsent : row.send.max = row.send.iss)
    (recovery : row.congestion.recovery = .None)
    (tsOffer : row.send_cold.active_ts_offer = .Current)
    (credit : row.send_cold.limited_credit = 0#u8) :
    SynSentFresh row inc where
  ack_far := ack
  unacked_zero := unacked
  urgent_clear := urgent
  no_kept_fin := TcpLayerTopRowReads.noKeptFin_of_far earlyFin
  no_owed := by rw [proto]; rfl
  ts_bytes_small := by rw [tsBytes]; decide
  ts_bytes_at_le := Nat.le_of_eq (congrArg (fun x : U64 => x.val) tsAt)
  prev_loss_zero := prevLoss
  ece_clear := by rw [ecnState]; simp [conn.EcnState.OFF]
  hold_clear := by rw [ecnState]; simp [conn.EcnState.OFF]
  early_far := earlyFin
  bytes_zero := fun _ => by rw [proto]; rfl
  stamps_off := stamps
  probe_far := probeSince
  our_syn := ourSynIss_of_noInitialSyn (by rw [proto]; intro t ht; simp [txs] at ht)
  ecn_off := agreedEcn
  active := opened
  recover_iss := recover
  handoff_sent := fun hlt => by rw [unsent] at hlt; exact absurd hlt (Nat.lt_irrefl _)
  not_fast := by rw [recovery]; exact fun e => nomatch e
  unsent_ts_offer := fun _ => tsOffer
  rewound_timeout := fun hlt => by rw [unsent] at hlt; exact absurd hlt (Nat.lt_irrefl _)
  limited_credit_zero := credit

/-- The SYN-SENT row facts `CrossingSynSentExtra` (`TcpLayerTopHandshakeSynSentCrossingCompose`)
names, from the row's `SynSentFresh`: Timestamps and ECN not agreed, no zero-window probe
running, and the open active. -/
theorem crossingSynSentExtra_of_fresh {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (fresh : SynSentFresh row inc) :
    row.agreed.stamps = .Off ∧ row.agreed.ecn = .Off ∧ row.retrans.probe_since = seq.FAR ∧
      row.opened = .Active :=
  ⟨fresh.stamps_off, fresh.ecn_off, fresh.probe_far, fresh.active⟩

end ourSyn

end TcpLayerTopRowsInvPlusAccept

#print axioms TcpLayerTopRowsInvPlusAccept.unsent_of_empty
#print axioms TcpLayerTopRowsInvPlusAccept.accept_syn_unsent
#print axioms TcpLayerTopRowsInvPlusAccept.unsent_of_tsOffset
#print axioms TcpLayerTopRowsInvPlusAccept.reopen_unsent
#print axioms TcpLayerTopRowsInvPlusAccept.ourSynIss_of_noInitialSyn
#print axioms TcpLayerTopRowsInvPlusAccept.ourSynIss_snoc_firstSyn
#print axioms TcpLayerTopRowsInvPlusAccept.ourSynIss_snoc_resent
#print axioms TcpLayerTopRowsInvPlusAccept.awaitedSyns_of_crossing_fresh
#print axioms TcpLayerTopRowsInvPlusAccept.crossingSynSentExtra_of_fresh
#print axioms TcpLayerTopRowsInvPlusAccept.synSentFresh_of_open
