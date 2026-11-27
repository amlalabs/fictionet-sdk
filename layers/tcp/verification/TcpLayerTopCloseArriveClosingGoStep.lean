import TcpLayerTopCloseArriveClosingGo
import TcpLayerTopDataGeneralGoAdvReact

/-! # Phase 3 (close): the processed row of a CLOSING or LAST-ACK arrival past the ACK check

RFC 9293 §3.10.7.4, fifth check, CLOSING STATE: "In addition to the
processing for the ESTABLISHED state, if the ACK acknowledges our FIN, then
enter the TIME-WAIT state; otherwise, ignore the segment." LAST-ACK STATE:
"The only thing that can arrive in this state is an acknowledgment of our
FIN." Seventh check (segment text), CLOSE-WAIT, CLOSING, LAST-ACK and
TIME-WAIT STATES: "This should not occur since a FIN has been received from
the remote side. Ignore the segment text." Eighth check (FIN), CLOSING and
LAST-ACK STATES: "Remain in the ... state."

The Rust runs the ESTABLISHED processing of the ACK (`arrive_ack_with`:
SND.UNA advance, window update, congestion and loss steps) on these rows; a
CLOSING row whose FIN the ACK covers enters TIME-WAIT there. The rest of the
`Go` tail (`heard`, `note_timestamp`, the ECN steps) runs as on ESTABLISHED,
and `arrive_text` takes no text: a FIN only owes an ACK (CLOSING, LAST-ACK)
or re-enters TIME-WAIT at the row's clock.

* `GoKeep`: what the `Go` tail keeps of the row: the state, the clock, the
  receiving side, the generation, the ends, the reports, the deferred bit and
  the negative advice owed. `heard_keep`, `note_timestamp_keep`,
  `arrive_text_fin_keep` (the text stage after the peer's FIN).
* `close_go_row`: on a CLOSING or LAST-ACK row past the ACK check with an
  acceptable segment, the row `arrive_open_general_with` leaves is CLOSING,
  LAST-ACK or TIME-WAIT and keeps the clauses `ProcOut` reads of it.
* `close_go_recvOk`: the processed decision, with no out-of-order positions
  queued, meets `RecvOk` (`TcpLayerTopDataGeneralGoTextRecv.recvOk_go`).
* `close_go_procOut`: `ProcOut` of the processed row given its
  `ProcRowOk`, through the reads of the receive and its reactions
  (`TcpLayerTopDataGeneralGoAdvReact.go_slice_reads_open`) and the host-step
  clauses (`TcpLayerTopDataGeneralGoAdvReact.procOut_of_adv`), the ESTABLISHED
  machinery stated for any open row.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralOpenBranch

set_option autoImplicit false

namespace TcpLayerTopCloseArriveClosingGoStep

open TcpLayerArrive (ok_inj)
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)

/-! ## What the `Go` tail keeps -/

section Keep

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The clauses of the row the `Go` tail keeps. -/
structure GoKeep (x d : conn.Conn B E) : Prop where
  state : d.state = x.state
  now : d.now = x.now
  recv : d.recv = x.recv
  gen : d.generation = x.generation
  ends : d.ends = x.ends
  reports : d.reports = x.reports
  deferred : (d.cold_mask.val &&& conn.COLD_DEFERRED.val) =
    (x.cold_mask.val &&& conn.COLD_DEFERRED.val)
  advice : d.retrans.negative_advice_owed = x.retrans.negative_advice_owed

theorem GoKeep.refl (x : conn.Conn B E) : GoKeep x x :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem GoKeep.trans {x y z : conn.Conn B E} (h1 : GoKeep x y) (h2 : GoKeep y z) : GoKeep x z :=
  ⟨h2.state.trans h1.state, h2.now.trans h1.now, h2.recv.trans h1.recv, h2.gen.trans h1.gen,
    h2.ends.trans h1.ends, h2.reports.trans h1.reports, h2.deferred.trans h1.deferred,
    h2.advice.trans h1.advice⟩

theorem heard_keep (x d : conn.Conn B E) (now : U64)
    (h : alive.Conn.heard iR iM eR eM x now = ok d) : GoKeep x d := by
  obtain ⟨d', h', hoff, hon⟩ := TcpLayerTopCloseArriveSyncSpec.heard_spec iR iM eR eM x now
  rw [h] at h'
  obtain rfl := ok_inj h'
  cases hid : x.idle with
  | Off => rw [hoff hid]; exact GoKeep.refl _
  | On =>
    obtain ⟨tm, heq, -⟩ := hon hid
    rw [heq]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem note_timestamp_keep (x d : conn.Conn B E) (sg : arrive.Seg)
    (hlim : x.recv.next.val < seq.LIMIT.val)
    (h : arrive.Conn.note_timestamp iR iM eR eM x sg = ok d) : GoKeep x d := by
  obtain ⟨d', h', hform⟩ := TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec iR iM eR eM x sg hlim
  rw [h] at h'
  obtain rfl := ok_inj h'
  revert hform
  cases sg.stamps with
  | none => intro hform; rw [hform]; exact GoKeep.refl _
  | some q =>
    rcases q with ⟨v, e⟩
    rintro ⟨pos, -, hform⟩
    rw [hform]
    split
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact GoKeep.refl _

private theorem u64_max_eq : UScalar.max UScalarTy.U64 = 2 ^ 64 - 1 := by
  rw [UScalar.max_def]; simp [UScalarTy.numBits]

private theorem add_ok {ty : UScalarTy} (x y : UScalar ty) (h : x.val + y.val ≤ UScalar.max ty) :
    ∃ z : UScalar ty, x + y = ok z ∧ z.val = x.val + y.val :=
  ok_of_spec (UScalar.add_spec (x := x) (y := y) h)

/-- `arrive_text` on a CLOSING, LAST-ACK or TIME-WAIT row after the peer's FIN
(RFC 9293 §3.10.7.4, seventh check: "Ignore the segment text"): no text is
taken, a FIN owes an ACK (and in TIME-WAIT re-enters it at the row's clock),
and the row keeps what `GoKeep` lists. -/
theorem arrive_text_fin_keep (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (hst : c.state = .Closing ∨ c.state = .LastAck ∨ c.state = .TimeWait)
    (hfin : c.recv.fin = true)
    (bounded : c.recv.next.val < seq.LIMIT.val) :
    ∃ final, arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok final ∧ GoKeep c final := by
  have stateRead : (match c.state with
      | .Closed => ok (conn.State.Closed, false) | .Listen => ok (conn.State.Listen, false)
      | .SynSent => ok (conn.State.SynSent, false) | .SynReceived => ok (conn.State.SynReceived, false)
      | .Established => ok (conn.State.Established, true) | .FinWait1 => ok (conn.State.FinWait1, true)
      | .FinWait2 => ok (conn.State.FinWait2, true) | .CloseWait => ok (conn.State.CloseWait, false)
      | .Closing => ok (conn.State.Closing, false) | .LastAck => ok (conn.State.LastAck, false)
      | .TimeWait => ok (conn.State.TimeWait, false)) = ok (c.state, false) := by
    rcases hst with h | h | h <;> rw [h]
  have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  obtain ⟨position, lifted, positionValue⟩ := ok_of_spec
    (lift_seq_spec c.recv.next seg.seq (by rw [limit] at bounded; omega))
  have positionBound : position.val ≤ c.recv.next.val + 2 ^ 31 := by
    rw [positionValue]
    unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist
    split <;> omega
  have synBound : (core.convert.num.FromU64Bool.from ((seg.flags &&& arrive.SYN) != 0#u8)).val ≤ 1 := by
    cases ((seg.flags &&& arrive.SYN) != 0#u8) <;> decide
  obtain ⟨textPosition, added, _⟩ := add_ok position
    (core.convert.num.FromU64Bool.from ((seg.flags &&& arrive.SYN) != 0#u8))
    (by rw [u64_max_eq]; rw [limit] at bounded; omega)
  have pending : ∃ next : conn.Conn B E,
      (if (seg.flags &&& arrive.FIN) != 0#u8 then
        if c.recv.fin || (c.recv.next < c.recv.edge) then arrive.Conn.arrive_fin iR iM eR eM c
        else ok { c with incarnation.ack_owed := true }
       else ok c) = ok next ∧ GoKeep c next := by
    obtain ⟨c', hrun, hdup, -⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec iR iM eR eM c bounded
    have hkeep : GoKeep c c' := by
      by_cases htw : c.incarnation.state = .TimeWait
      · obtain ⟨tm, hc', -⟩ := (hdup hfin).1 htw
        rw [hc']
        exact ⟨htw.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · rw [(hdup hfin).2 htw]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    by_cases fin : (seg.flags &&& arrive.FIN) != 0#u8
    · exact ⟨c', by simp only [fin, hfin, Bool.true_or, ↓reduceIte, hrun], hkeep⟩
    · exact ⟨c, by simp only [fin, Bool.false_eq_true, ↓reduceIte], GoKeep.refl _⟩
  obtain ⟨next, pendingRun, hkn⟩ := pending
  have execute : arrive.Conn.arrive_text iR iM eR eM c seg bytes =
      (if next.recv.next >= seq.LIMIT then arrive.Conn.reset iR iM eR eM next else ok next) := by
    unfold arrive.Conn.arrive_text
    refine (congrArg (fun result => Std.bind result _)
      (?_ : _ = ok (c.state, false))).trans ?_
    · exact stateRead
    simp only [bind_ok, uncurry_apply_pair, lifted, TcpLayerTopCloseArriveSpec.arrive_has_spec, lift,
      added, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have unchanged : ({ c with incarnation.state := c.incarnation.state } : conn.Conn B E) = c := by
      cases c; rfl
    simp only [unchanged, bind_ok, Bool.and_true, pendingRun]
  have hnr : ¬ (next.recv.next >= seq.LIMIT) := by
    rw [hkn.recv]; intro h
    have : seq.LIMIT.val ≤ c.recv.next.val := h
    omega
  exact ⟨next, by rw [execute]; simp only [hnr, ↓reduceIte], hkn⟩

end Keep

#print axioms heard_keep
#print axioms note_timestamp_keep
#print axioms arrive_text_fin_keep

/-! ## The native run on a CLOSING or LAST-ACK row past the ACK check -/

section Row

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

private theorem limit_eq : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide

private theorem bool_cases {b : Bool} {P : Prop} (h0 : b = false → P) (h1 : b = true → P) : P := by
  cases b
  · exact h0 rfl
  · exact h1 rfl

/-- **The row a CLOSING or LAST-ACK arrival past the ACK check leaves**
(RFC 9293 §3.10.7.4). On a CLOSING or LAST-ACK row (`OpenEnv`, the peer's
FIN received), a segment without <RST> or <SYN>, with <ACK>, that the receive
test accepts (`rxVerd = .accept`) and whose ACK check answered `Go`: the row
`arrive_open_general_with` leaves is CLOSING, LAST-ACK or TIME-WAIT, with the
generation, the ends, the clock, the reports, the deferred bit and the
negative advice of the row it ran on. -/
theorem close_go_row (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv lwB lwE c a p rs)
    (hst : c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {s : Segment} (hseg : SegRel sg s)
    (hrst : s.header.flags.rst = false) (hsyn : s.header.flags.syn = false)
    (hack : s.header.flags.ack = true) (hverd : rxVerd c s = .accept)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (arrive.Reply.None, c')) :
    (c'.state = .Closing ∨ c'.state = .LastAck ∨ c'.state = .TimeWait) ∧
      c'.generation = c.generation ∧ c'.ends = c.ends ∧ c'.now = c.now ∧
      c'.reports = c.reports ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      c'.retrans.negative_advice_owed = c.retrans.negative_advice_owed := by
  have hB2 : c.recv.next.val < 2 ^ 62 := by have := env.next_lim; rw [limit_eq] at this; exact this
  have hfl : s.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  -- The verdict `.accept`: no missing TSopt, no PAWS rejection, in the window.
  have hmiss : rxMissing c s = false := by
    cases h0 : rxMissing c s
    · rfl
    · simp [rxVerd, h0] at hverd
  have hrej : rxPawsRej c s = false := by
    cases h0 : rxPawsRej c s
    · rfl
    · simp [rxVerd, hmiss, h0] at hverd
  have hin : rxInWin c s = true := by
    cases h0 : rxInWin c s
    · simp [rxVerd, hmiss, hrej, h0] at hverd
    · rfl
  have hm' : missingStamp c sg = false := by rw [missingStamp_eq c hseg hrst]; exact hmiss
  have hp' : pawsRejects c sg = false := by rw [pawsRejects_eq c hseg]; exact hrej
  have hacc_true : ∀ L W isAcc, arrive.segment_length sg = ok L →
      conn.Conn.receive_window iR iM eR eM c = ok W →
      arrive.acceptable c.recv.next W sg.seq L = ok isAcc → isAcc = true := by
    intro L W isAcc hL hW hacc
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
    rw [hW] at hW'
    obtain rfl := TcpLayerArrive.ok_inj hW'
    rw [acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL hWv hacc]
    exact hin
  have hpass : ChecksPass iR iM eR eM c sg :=
    ⟨hp', fun L W isAcc _ hL hW hacc _ => Or.inl (hacc_true L W isAcc hL hW hacc)⟩
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail⟩ :=
    TcpLayerTopDataGeneralGo.aogw_go_tail iR iM eR eM c sg bytes sack sack_len ce _ c' c2
      hrun hr' hm' hpass hsyn' hack' hgo
  have hA : isAcc = true := hacc_true L W isAcc hL hW hacc
  -- The ACK check.
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  have hstate6 : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := by
    rcases hst with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  obtain ⟨ack, step', c2', hstep', -, hout, hin⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec iR iM eR eM lwB lwE
      c sg sack sack_len hstate6 env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn
    have h1 := (hout (by omega)).1
    cases h1
  obtain ⟨-, hdef2, -, -, -, -, -, -, -, -, -, -, -, -, hrecv2, hnow2, hends2, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hgen2,
    -, -, -, -, -, -, -, -,
    -, -, hadv2, -, -, -, -, -, -, -, -, -, hfa⟩ := hin hrange
  -- The ACK check keeps the state, or takes CLOSING to TIME-WAIT; it keeps the reports.
  have hfa' : (c2.state = .Closing ∨ c2.state = .LastAck ∨ c2.state = .TimeWait) ∧
      c2.reports = c.reports := by
    refine bool_cases (b := match c.send.fin with
      | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
      | _ => false) (fun h => ?_) (fun h => ?_)
    · obtain ⟨-, hs, -, -, hrep, -⟩ := hfa.1 h
      rw [hs]
      rcases hst with h' | h'
      · exact ⟨Or.inl h', hrep⟩
      · exact ⟨Or.inr (Or.inl h'), hrep⟩
    · rcases hst with h' | h'
      · obtain ⟨-, hs, -, -, -, hrep, -⟩ := (hfa.2 h).2.1 h'
        exact ⟨Or.inr (Or.inr hs), hrep⟩
      · obtain ⟨hdrop, -⟩ := (hfa.2 h).2.2.1 h'
        cases hdrop
  have hnc2 : c2.state ≠ .Closed := by
    rcases hfa'.1 with h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have hdef2' : (c2.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (c.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    rw [hdef2]
    cases h2 : c2.state <;> first | rfl | exact absurd h2 hnc2
  -- `heard`, the Timestamps step and the ECN steps.
  have k3 : GoKeep c2 c3 := heard_keep iR iM eR eM c2 c3 c2.now hc3
  have k4 : GoKeep c3 c4 := by
    cases hs : c3.agreed.stamps with
    | On =>
      exact note_timestamp_keep iR iM eR eM c3 c4 sg
        (by rw [k3.recv, hrecv2]; exact env.next_lim) (hc4a hA hs)
    | Off => rw [hc4b (fun _ => hs)]; exact GoKeep.refl _
  have k5 : GoKeep c4 c5 := by
    by_cases hce : ce = true ∧ c4.agreed.ecn = .On
    · obtain ⟨mask, hm, hmask, -⟩ := TcpLayerTopCloseArriveSpec.refresh_cold_mask_spec iR iM eR eM
        { c4 with incarnation.ecn := { TcpLayerTopDataGeneralGo.tailEcn c4 sg with ece_owed := true } }
      rw [hc5a hA hce.1 hce.2] at hm
      obtain rfl := ok_inj hm
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hmask, rfl⟩
    · have hoff : ce = true → c4.agreed.ecn = .Off := fun hc => by
        cases he : c4.agreed.ecn with
        | Off => rfl
        | On => exact absurd ⟨hc, he⟩ hce
      rw [hc5b hoff]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have k25 : GoKeep c2 c5 := (k3.trans k4).trans k5
  -- The text stage takes no text.
  obtain ⟨final, hrun6, k6⟩ := arrive_text_fin_keep iR iM eR eM c5 sg bytes
    (by rw [k25.state]; exact hfa'.1) (by rw [k25.recv, hrecv2]; exact hrfin)
    (by rw [k25.recv, hrecv2]; exact env.next_lim)
  rw [hc6] at hrun6
  obtain rfl := ok_inj hrun6
  obtain ⟨-, -, hncl⟩ := htail hA
  have hnc6 : c6.state ≠ .Closed := by rw [k6.state, k25.state]; exact hnc2
  obtain ⟨u, -, hc'⟩ := hncl hnc6
  have k7 : GoKeep c6 c' := by rw [hc']; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have k : GoKeep c2 c' := (k25.trans k6).trans k7
  exact ⟨by rw [k.state]; exact hfa'.1, k.gen.trans hgen2, k.ends.trans hends2, k.now.trans hnow2,
    k.reports.trans hfa'.2, k.deferred.trans hdef2', k.advice.trans hadv2⟩

end Row

#print axioms close_go_row

/-! ## The processed decision and the host step -/

section Step

open TcpLayerTopDataGeneralGo (ProcOut UrgentSet segRel_of_take connectionPortsOk_snoc_rx)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk burstEs advRest go_slice_reads_open procOut_of_adv)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)

/-- A LAST-ACK row has received the peer's FIN (`lastAck` names the peer's
FIN in the log; `rcv_sync` gives `recv.fin`). -/
theorem lastAck_recv_fin {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc lwB lwE l nm row inc)
    (hst : row.state = .LastAck) :
    row.recv.fin = true := by
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hnss : row.state ≠ .SynSent := by rw [hst]; intro h; cases h
  obtain ⟨_, _, _, _, _, hpf, _⟩ := hm.rcv_sync hft hnss
  have hla : lastAck inc.agreed inc.proto = true := by
    have h := (hm.state_sync hft).2.2.1
    rw [hst] at h
    exact h
  have hpeer : (peerFinSeq inc.agreed inc.proto).isSome = true := by
    simp only [lastAck, Bool.and_eq_true] at hla
    exact hla.2
  rw [hpeer] at hpf
  exact hpf.symm

#print axioms lastAck_recv_fin

/-- **The processed row of a CLOSING or LAST-ACK arrival past the ACK check**
(RFC 9293 §3.10.7.4, fifth to eighth checks). The selected row `c` is
CLOSING or LAST-ACK (`OpenEnv`, the record's last log `inc`); the segment,
decoded by `Tcp.take_general` from `bytes`, carries <ACK> without <RST> or
<SYN>, the receive test accepts it (`hverd`), the processing action is
right for it (`hact`, the shared classifier's `ackStage`), it is not
discarded at ingress (`hingress`), and its ports and local address are the
pair's. `arrive_ack_with` answered `Go` and `arrive_open_general_with` left
`c'`. The decision `.process`, with no out-of-order positions queued (the
text stage takes no text), the CE mark taken when ECN is on and the RTT
sample `samp`, meets `RecvOk`; the host reads the record's log with the
arrival, the receive's own reactions (`hreact`) and the reactions `rs`
after them (`hstep`); and `c'` meets `ProcOut` given its `ProcRowOk`.

Named inputs, as for ESTABLISHED (`TcpLayerTopDataGeneralGoAdvReact.goStep_adv`):
`hsamp` (the RTT sample is the echoed timestamp's), `hfresh` (the ACK
deadlines of the old log), the reactions and their RFC justifications
(`hreact`, `hrs`, `hstep`), and `hsettled` when SND.UNA is still ISS (a
CLOSING row reached by a simultaneous open before our SYN was acknowledged). -/
theorem close_go_procOut {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hst : c.state = .Closing ∨ c.state = .LastAck)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hrecv : Received net bts (.accept arv.segment))
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hbts : bts = tcpOcts bytes.val)
    (hrep : TcpSegmentRfc.Rep decoded.options arv.segment.options)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hnet : network inc.pair = some net)
    (hloc : m.localAddress = inc.pair.localSocket.address)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hv2 : rxVerd c arv.segment ≠ .dropMissingTs)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hingress : Lookup.discardsIngress arv = false)
    (hact : ∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q samp))
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    -- the slice: the receive test accepts the segment
    (hverd : rxVerd c arv.segment = .accept)
    -- named inputs
    (samp : Option UInt32)
    (hsamp : ∀ sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto
        (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort c.now.val - v.2)
    (hfresh : (tcpHostForm config.receive_bytes key).Recoverable l
        ((tcpHostForm config.receive_bytes key).clock l now) →
      ∀ idx r, inc.proto[idx]? = some (.received r) →
        needsAck inc.agreed (inc.proto.take idx) r = true →
        r.t + ackDelayMs ≤ (tcpHostForm config.receive_bytes key).clock l now →
        ∃ k tx, idx < k ∧ k < inc.proto.length ∧ inc.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc.agreed (inc.proto.take idx) r tx = true)
    (hsettled : c.send.una = c.send.iss →
      crossingSyns inc.proto = true → crossingOptionsSettled inc.proto = true)
    (optRtt : Option Nat) (optCong : Option CongestionVars) (emitCwndRed : Bool)
    (hreact : AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
      (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp) m optRtt none optCong
      emitCwndRed)
    (rs : List (Entry Msg)) (hrs : ∀ e ∈ rs, Reaction e ∧ e.time = c.now.val)
    (hstep : ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
      (entries inc.log ++
        Entry.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp) m ::
        burstEs c.now.val optRtt none optCong emitCwndRed)
      rs) :
    let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp
    let es : List (Entry Msg) := burstEs x.t optRtt none optCong emitCwndRed ++ rs
    let rest : List (CallsEv Msg) := advRest (slotRecordId at_ c) x.t optRtt none optCong emitCwndRed rs
    let inc' := procInc inc (Entry.received x m :: es)
    let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
    RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x ∧
    (c'.state = .Closing ∨ c'.state = .LastAck ∨ c'.state = .TimeWait) ∧
    (ProcRowOk mem laws config key s' l' at_ c' inc' →
      ProcOut mem laws config key s' cs l ((tcpHostForm config.receive_bytes key).clock l now)
        at_ c c' init inc x m rest inc' none) := by
  intro x es rest inc' l'
  obtain ⟨hseg, -, -, -⟩ := segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  have hft : HasFourTuple c.state := by rcases hst with h0 | h0 <;> rw [h0] <;> trivial
  have hnss : c.state ≠ .SynSent := by rcases hst with h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hrfin : c.recv.fin = true := by
    rcases hst with h0 | h0
    · exact TcpLayerTopCloseArriveClosingHost.closing_recv_fin hmatch0 h0
    · exact lastAck_recv_fin hmatch0 h0
  obtain ⟨hst', gen, ends, clk, hreports, defbit, adv⟩ :=
    close_go_row (bufLaw laws) (runsLaw laws) env hst hrfin hseg hrst hsyn hack hverd hgo hrun
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  -- `RecvOk` of the decision: the action is the classifier's; nothing is queued.
  have hrq : ReceiveQueueOk inc.agreed inc.proto x := by
    unfold ReceiveQueueOk
    split
    · rfl
    · intro y hy; cases hy
  have hrecvx : RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x :=
    TcpLayerTopDataGeneralGoTextRecv.recvOk_go config.receive_bytes key net env c.now.val bts arv
      hrecv rfl hdisc hv2 hrst hsyn hack arv.ce (fun h0 => h0) (fun h0 _ => h0)
      (hmatch0.ecn_sync hft).2.2.1 [] samp (hact _ _ _) hrq hsamp
  -- The log step: the receive and its reactions, read by the host.
  have hla : lastAck inc.agreed inc.proto = true → ourFinAcked inc.agreed inc.proto = false := by
    intro _
    have h0 := (hmatch0.state_sync hft).2.2.2
    rcases hst with h1 | h1 <;> rw [h1] at h0 <;> exact h0
  have hsui := (hRows.syn_una_iss_sync at_ c hslot hft).2
  have hset : crossingSyns inc.proto = true → crossingOptionsSettled inc.proto = true := by
    rcases Nat.lt_or_ge c.send.iss.val c.send.una.val with hiu | hge
    · have hsynA : (sndState inc.agreed inc.proto).synAcked = true := by
        have hss := hmatch0.snd_sync hft (by have := env.una_le_max; omega)
        rw [hss.2.2.2.1]; exact decide_eq_true hiu
      have hestL : established inc.agreed inc.proto = true := by
        unfold established; rw [env.peer_syn, hsynA]; rfl
      exact (hmatch0.agreed_sync hft hnss).2.2.2.2.2 hestL
    · exact hsettled (UScalar.eq_of_val_eq (by have := env.iss_le_una; omega))
  have hpeer : (peerFinSeq inc.agreed inc.proto).isSome = true := by
    obtain ⟨_, _, _, _, _, hpf, _⟩ := hmatch0.rcv_sync hft hnss
    rw [hpf]; exact hrfin
  have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ x.t := by
    intro ev hev te hte
    have h1 := hrel.clock_inv.host_time_le ev hev te hte
    have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
      rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
    show te ≤ c.now.val
    rw [hnow]; omega
  have hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig
      inc.agreed (entries inc.log) x := by
    constructor <;> intro impossible <;> cases impossible
  have hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair arv (.tcb inc.pair) :=
    ⟨hingress, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff hR hRows inc.pair).mpr
      ⟨at_, c, hslot, hft, hmatch0.pair_eq hft⟩⟩
  obtain ⟨hreads, -⟩ := go_slice_reads_open config.receive_bytes key net
    (bufLaw laws) (runsLaw laws) (optUrg := none) (rs := rs) hR hcs_nm env hmatch0 hset hla
    hnet hrecvx rfl hsyn hchallenge (fun _ h0 => by cases h0)
    (fun _ hnone => absurd hpeer (by
      cases hp : peerFinSeq inc.agreed inc.proto with
      | none => simp
      | some v => rw [hp] at hnone; cases hnone))
    (connectionPortsOk_snoc_rx hR hmatch0.in_names hmem ⟨hdst, hsrc⟩) htimeH
    (hloc.trans (TcpLayerTopRecoverable.network_localAddress hnet).symm) hret ⟨hdst, hsrc, hloc⟩
    hdispatch hreact hrs hstep
  refine ⟨hrecvx, hst', fun hok => ?_⟩
  have hnc : c'.state ≠ .Closed := by rcases hst' with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hnl : c'.state ≠ .Listen := by rcases hst' with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  exact procOut_of_adv (x := x) (m := m) (optRtt := optRtt) (optUrg := none) (optCong := optCong)
    (emitCwndRed := emitCwndRed) (rs := rs) hrel hR hRows hcs_nm hmatch0 hnow rfl hsyn hfresh hrs
    hreads gen ends hnc hnl clk defbit adv
    (fun _ => by unfold rowPendingReports; rw [hreports]; exact ⟨rfl, rfl⟩)
    (fun _ h0 => by cases h0) hok

#print axioms close_go_procOut

end Step

/-! ## The producer of `CloseGoStep` -/

section Producer

open TcpLayerTopCloseArriveClosingGo (CloseGoStep)
open TcpLayerTopDataGeneralGo (ProcOut)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk burstEs advRest)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)

/-- `CloseGoStep` on the arrivals whose receive verdict meets `P`. -/
def CloseGoStepWhen (P : PawsVerdict → Prop) : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool},
    TcpTopRel mem laws config key s l h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
    RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
    SlotSome mem s at_ c →
    (c.state = .Closing ∨ c.state = .LastAck) →
    cs (slotRecordId at_ c) = init ++ [inc] →
    RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
    TcpLayerTopDataGeneralClassify.OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs →
    c.now.val = (tcpHostForm config.receive_bytes key).clock l now →
    Received net bts (.accept arv.segment) →
    fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded) →
    arrive.seg_of decoded (Slice.len bytes) = ok sg →
    bts = tcpOcts bytes.val →
    TcpSegmentRfc.Rep decoded.options arv.segment.options →
    (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false →
    (∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false) →
    (ce = true → arv.ce = true) →
    network inc.pair = some net →
    m.localAddress = inc.pair.localSocket.address →
    arv.segment.header.dstPort = inc.pair.localSocket.port →
    arv.segment.header.srcPort = inc.pair.remoteSocket.port →
    (arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood) →
    TcpLayerTopDataGeneralRx.rxVerd c arv.segment ≠ .rejectSendAck →
    TcpLayerTopDataGeneralRx.rxVerd c arv.segment ≠ .dropMissingTs →
    arv.segment.header.flags.rst = false → arv.segment.header.flags.syn = false →
    arv.segment.header.flags.ack = true →
    Lookup.discardsIngress arv = false →
    (∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
      (TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process ceHon q samp)) →
    arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2) →
    arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c') →
    s'.clock.val = (tcpHostForm config.receive_bytes key).clock l now →
    s'.owed = s.owed → s'.owed_start = s.owed_start → s'.owed_len = s.owed_len →
    s'.key = s.key → s'.turn = s.turn →
    s'.reports_owed = (s.reports_owed || c.reports.pending || c'.reports.pending) →
    s'.advice_owed = s.advice_owed →
    s'.deferred_mask = s.deferred_mask → s'.deferred_at = s.deferred_at →
    mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows →
    (∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) →
    mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some c') →
    P (rxVerd c arv.segment) →
    ∃ ceHon q samp rest inc' urg,
      TcpLayerTopDataGeneralGo.ProcOut mem laws config key s' cs l
        ((tcpHostForm config.receive_bytes key).clock l now) at_ c c' init inc
        (TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process ceHon q samp) m rest inc' urg

/-- What the Phase 2 Go machinery leaves named on an acceptable CLOSING or
LAST-ACK arrival past the ACK check, as on ESTABLISHED
(`TcpLayerTopDataGeneralGoAdvReact.goStep_adv`): the RTT sample of the
decision and its timestamp witness, the ACK deadlines of the old log, the
settled crossing SYN options while SND.UNA is ISS, the receive's own
reactions with their RFC justifications and the reactions after them, and
the processed row's `ProcRowOk` against the log they make. -/
def CloseGoInputs : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool},
    TcpTopRel mem laws config key s l h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
    RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
    SlotSome mem s at_ c →
    (c.state = .Closing ∨ c.state = .LastAck) →
    cs (slotRecordId at_ c) = init ++ [inc] →
    RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
    TcpLayerTopDataGeneralClassify.OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs →
    c.now.val = (tcpHostForm config.receive_bytes key).clock l now →
    Received net bts (.accept arv.segment) →
    fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded) →
    arrive.seg_of decoded (Slice.len bytes) = ok sg →
    bts = tcpOcts bytes.val →
    TcpSegmentRfc.Rep decoded.options arv.segment.options →
    (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false →
    (∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false) →
    (ce = true → arv.ce = true) →
    network inc.pair = some net →
    m.localAddress = inc.pair.localSocket.address →
    arv.segment.header.dstPort = inc.pair.localSocket.port →
    arv.segment.header.srcPort = inc.pair.remoteSocket.port →
    (arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood) →
    TcpLayerTopDataGeneralRx.rxVerd c arv.segment ≠ .rejectSendAck →
    TcpLayerTopDataGeneralRx.rxVerd c arv.segment ≠ .dropMissingTs →
    arv.segment.header.flags.rst = false → arv.segment.header.flags.syn = false →
    arv.segment.header.flags.ack = true →
    Lookup.discardsIngress arv = false →
    (∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
      (TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process ceHon q samp)) →
    arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2) →
    arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c') →
    s'.clock.val = (tcpHostForm config.receive_bytes key).clock l now →
    s'.owed = s.owed → s'.owed_start = s.owed_start → s'.owed_len = s.owed_len →
    s'.key = s.key → s'.turn = s.turn →
    s'.reports_owed = (s.reports_owed || c.reports.pending || c'.reports.pending) →
    s'.advice_owed = s.advice_owed →
    s'.deferred_mask = s.deferred_mask → s'.deferred_at = s.deferred_at →
    mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows →
    (∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) →
    mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some c') →
    rxVerd c arv.segment = .accept →
    ∃ (samp : Option UInt32) (optRtt : Option Nat) (optCong : Option CongestionVars)
      (emitCwndRed : Bool) (rs : List (Entry Msg)),
      let x := TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp
      let es : List (Entry Msg) := burstEs x.t optRtt none optCong emitCwndRed ++ rs
      let rest : List (CallsEv Msg) :=
        advRest (slotRecordId at_ c) x.t optRtt none optCong emitCwndRed rs
      let inc' := procInc inc (Entry.received x m :: es)
      let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
      (∀ sample, samp = some sample →
        tsOkNow inc.agreed inc.proto = true ∧ acksNew inc.agreed inc.proto x = true ∧
        ∃ v ∈ arv.segment.tsValues, TcpLayerTopDataGeneralRx.rxTsVal c arv.segment = some v.1 ∧
          sample = (tcpLocalConfigOf config.receive_bytes key).tsValue net
            arv.segment.header.dstPort arv.segment.header.srcPort c.now.val - v.2) ∧
      ((tcpHostForm config.receive_bytes key).Recoverable l
          ((tcpHostForm config.receive_bytes key).clock l now) →
        ∀ idx r, inc.proto[idx]? = some (.received r) →
          needsAck inc.agreed (inc.proto.take idx) r = true →
          r.t + ackDelayMs ≤ (tcpHostForm config.receive_bytes key).clock l now →
          ∃ k tx, idx < k ∧ k < inc.proto.length ∧ inc.proto[k]? = some (.sent tx) ∧
            tx.t < r.t + ackDelayMs ∧ acksRx inc.agreed (inc.proto.take idx) r tx = true) ∧
      (c.send.una = c.send.iss →
        crossingSyns inc.proto = true → crossingOptionsSettled inc.proto = true) ∧
      AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
        x m optRtt none optCong emitCwndRed ∧
      (∀ e ∈ rs, Reaction e ∧ e.time = c.now.val) ∧
      ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++ Entry.received x m :: burstEs c.now.val optRtt none optCong emitCwndRed)
        rs ∧
      ProcRowOk mem laws config key s' l' at_ c' inc'

/-- **`CloseGoStep` on an acceptable segment**, from the named inputs
(`CloseGoInputs`) through `close_go_procOut`. -/
theorem closeGoStep_accept (inputs : CloseGoInputs) : CloseGoStepWhen (· = .accept) := by
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
    bytes netR decoded sack sack_len ce
    hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 env hnow hrecv hdec hsg hbts hrep hdisc hnc hce
    hnet hloc hdst hsrc hret hv1 hv2 hrst hsyn hack hingress hact hgo hrun hclk howed hstart hlen
    hkey hturn hrepo hadvo hdm hda hcnt hother hat hverd
  obtain ⟨samp, optRtt, optCong, emitCwndRed, rs, hsamp, hfresh, hsettled, hreact, hrs, hstep, hok⟩ :=
    inputs hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 env hnow hrecv hdec hsg hbts hrep hdisc
      hnc hce hnet hloc hdst hsrc hret hv1 hv2 hrst hsyn hack hingress hact hgo hrun hclk howed hstart
      hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat hverd
  obtain ⟨-, -, hout⟩ := close_go_procOut (s' := s') (m := m) hrel hR hRows hslot hst hcs_nm hmatch0
    env hnow hrecv hdec hsg hbts hrep hdisc hnet hloc hdst hsrc hret hv2 hrst hsyn hack hingress hact
    hgo hrun hverd samp hsamp hfresh hsettled optRtt optCong emitCwndRed hreact rs hrs hstep
  exact ⟨_, _, _, _, _, _, hout hok⟩

#print axioms closeGoStep_accept

/-- **`CloseGoStep` from its two receive verdicts.** A segment past the ACK
check is neither rejected by PAWS nor missing its TSopt (`CloseGoStep`'s
premises), so the receive test accepted it or it is outside the window with
the processing action right for it (RFC 9293 §3.10.7.4, first check: "If the
RCV.WND is zero, no segments will be acceptable, but special allowance
should be made to accept valid ACKs"). -/
theorem closeGoStep_of (accept : CloseGoStepWhen (· = .accept))
    (outside : CloseGoStepWhen (· = .outsideWindow)) : CloseGoStep := by
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
    bytes netR decoded sack sack_len ce
    hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 env hnow hrecv hdec hsg hbts hrep hdisc hnc hce
    hnet hloc hdst hsrc hret hv1 hv2 hrst hsyn hack hingress hact hgo hrun hclk howed hstart hlen
    hkey hturn hrepo hadvo hdm hda hcnt hother hat
  cases hv : rxVerd c arv.segment with
  | accept =>
    exact accept hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 env hnow hrecv hdec hsg hbts hrep
      hdisc hnc hce hnet hloc hdst hsrc hret hv1 hv2 hrst hsyn hack hingress hact hgo hrun hclk howed
      hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat hv
  | outsideWindow =>
    exact outside hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 env hnow hrecv hdec hsg hbts hrep
      hdisc hnc hce hnet hloc hdst hsrc hret hv1 hv2 hrst hsyn hack hingress hact hgo hrun hclk howed
      hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat hv
  | rejectSendAck => exact absurd hv hv1
  | dropMissingTs => exact absurd hv hv2

#print axioms closeGoStep_of

end Producer

end TcpLayerTopCloseArriveClosingGoStep
