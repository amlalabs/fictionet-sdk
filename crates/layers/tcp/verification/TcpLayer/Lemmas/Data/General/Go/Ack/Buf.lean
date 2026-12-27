import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Frame.ButKarn

/-! # The send buffer after an ACK (`TcpLayerTopDataGeneralGoAckBuf`)

An ACK that moves SND.UNA from `U` to `A` drops the acknowledged octets from
the front of the send buffer (`advance_una_inner`: `acked = min A finAt -
textStart`, then `consume`/`clear`). The log's send stream and the octets it
counts as sent are the same after the arrival's burst, so the buffer still
holds the octets written and not yet acknowledged:

* `stream_after_burst`: the burst adds no SEND call and no sent segment.
* `written_eq_go`, `send_buf_bytes_go`: `RowMatchesInc.written_eq` and
  `send_buf_bytes` for the processed row.

The Rust facts each lemma takes are those of `advance_una_inner`
(`TcpLayerTopDataCong.arrive_advance_una_inner_spec`): the buffer's length
and its bytes shifted by the octets consumed; without an advance the buffer
is unchanged.
-/

open Aeneas Aeneas.Std Result
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerTopDataGeneralGoLog TcpLayerTopDataGeneralGoAckObs

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

namespace TcpLayerTopDataGeneralGoAckBuf

variable {Bf Rn : Type}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}

/-- Where `advance_una_inner` stops counting acknowledged text: our FIN's
position once sent, else `FAR`. -/
def finAt (c : conn.Conn Bf Rn) : Nat :=
  match c.send.fin with
  | .Sent at' => at'.val
  | _ => seq.FAR.val

/-- An advancing ACK strictly below SND.MAX covers only text after our SYN
has been acknowledged. The send-buffer bound and the recorded FIN position
place any outstanding FIN at or after the ACK. -/
theorem ackedText_eq_before_max {c : conn.Conn Bf Rn} {ack : Nat}
    (synAcked : c.send.iss.val < c.send.una.val)
    (advancing : c.send.una.val < ack) (beforeMax : ack < c.send.max.val)
    (maxFar : c.send.max.val ≤ seq.FAR.val)
    (sendMax : c.send.max.val ≤ textStart c + c.send_buffer.len.val +
      (match c.send.fin with | .Sent at' => if c.send.una.val ≤ at'.val then 1 else 0 | _ => 0))
    (finPosition : ∀ at' : U64, c.send.fin = .Sent at' →
      (c.send.una.val ≤ at'.val → at'.val = textStart c + c.send_buffer.len.val) ∧
      (at'.val < c.send.una.val → c.send_buffer.len.val = 0)) :
    min ack (finAt c) - textStart c = ack - c.send.una.val := by
  have start : textStart c = c.send.una.val := by
    unfold textStart
    omega
  have beforeFin : ack ≤ finAt c := by
    cases fin : c.send.fin with
    | None | Queued =>
      simpa only [finAt, fin] using (Nat.le_of_lt beforeMax).trans maxFar
    | Sent at' =>
      obtain ⟨position, empty⟩ := finPosition at' fin
      simp only [finAt, fin, start] at sendMax ⊢
      by_cases outstanding : c.send.una.val ≤ at'.val
      · rw [ite_eq_left outstanding] at sendMax
        have endText := position outstanding
        rw [start] at endText
        omega
      · rw [ite_eq_right outstanding, empty (Nat.lt_of_not_ge outstanding)] at sendMax
        omega
  rw [Nat.min_eq_left beforeFin, start]

/-- The text an advancing ACK counts never exceeds `ack - SND.UNA`: the
SYN's and the FIN's positions are not text. -/
theorem ackedText_le (c : conn.Conn Bf Rn) (ack : Nat) :
    min ack (finAt c) - textStart c ≤ ack - c.send.una.val := by
  unfold textStart
  omega

/-- The text an advancing ACK up to SND.MAX counts (`advance_una_inner`'s
`acked`, the octets the congestion code reads): `ack - SND.UNA`, less one
when the ACK covers our sent FIN. The FIN occupies a sequence number but is
not data (RFC 5681 section 3.1 counts "previously unacknowledged bytes",
RFC 6582 section 3.2 step 3 "new data acknowledged"). On that ACK
(FIN-WAIT-1 to FIN-WAIT-2, CLOSING to TIME-WAIT, LAST-ACK) the count is one
below `CongestionStepOk`'s `ack - una`; every cwnd bound there grows with
the count except the non-SACK partial deflation, and a partial ACK is below
SND.MAX (`ackedText_eq_before_max`), where the two are equal. -/
theorem ackedText_eq_fin {c : conn.Conn Bf Rn} {ack : Nat}
    (synAcked : c.send.iss.val < c.send.una.val)
    (advancing : c.send.una.val < ack) (atMost : ack ≤ c.send.max.val)
    (maxFar : c.send.max.val ≤ seq.FAR.val)
    (sendMax : c.send.max.val ≤ textStart c + c.send_buffer.len.val +
      (match c.send.fin with | .Sent at' => if c.send.una.val ≤ at'.val then 1 else 0 | _ => 0))
    (finPosition : ∀ at' : U64, c.send.fin = .Sent at' →
      (c.send.una.val ≤ at'.val → at'.val = textStart c + c.send_buffer.len.val) ∧
      (at'.val < c.send.una.val → c.send_buffer.len.val = 0)) :
    min ack (finAt c) - textStart c = ack - c.send.una.val -
      (match c.send.fin with | .Sent at' => if at'.val < ack then 1 else 0 | _ => 0) := by
  have start : textStart c = c.send.una.val := by
    unfold textStart
    omega
  cases fin : c.send.fin with
  | None | Queued =>
    simp only [finAt, fin, start]
    omega
  | Sent at' =>
    obtain ⟨position, empty⟩ := finPosition at' fin
    simp only [finAt, fin, start] at sendMax position ⊢
    by_cases outstanding : c.send.una.val ≤ at'.val
    · have endText := position outstanding
      split at sendMax <;> split <;> omega
    · have noText := empty (Nat.lt_of_not_ge outstanding)
      split at sendMax <;> split <;> omega

private theorem react_not_sent {e : Entry Msg} (h : ReactEntry e) : ∀ s m, e ≠ .sent s m := by
  intro s m he
  rcases h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> cases he

/-- The burst of a `.process` arrival adds no SEND call and no sent segment. -/
theorem stream_after_burst (a : Agreed) (tr : List (Entry Msg)) (x : Rx) (m : RecvMore)
    (es : List (Entry Msg)) (hes : ∀ e ∈ es, ReactEntry e) :
    sendStream (tr ++ .received x m :: es) = sendStream tr ∧
    sentNew a (tr ++ .received x m :: es) = sentNew a tr := by
  constructor
  · unfold sendStream
    rw [List.filterMap_append, List.flatten_append]
    rw [(List.filterMap_eq_nil_iff (l := Entry.received x m :: es)).mpr ?_]
    · simp
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · rfl
    · rcases hes e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  · have key : ∀ (pre : List (Entry Msg)) (ys : List (Entry Msg)),
        (∀ e ∈ ys, ∀ s m, e ≠ .sent s m) → sentNew a (pre ++ ys) = sentNew a pre := by
      intro pre ys hys
      induction ys using List.reverseRecOn with
      | nil => rw [List.append_nil]
      | append_singleton w e ih =>
        rw [← List.append_assoc,
          TcpLayerTopCloseArriveOpenFinRfc.sentNew_snoc_nonSent a _ e
            (hys e (List.mem_append_right _ List.mem_cons_self))]
        exact ih fun e' he' => hys e' (List.mem_append_left _ he')
    apply key
    intro e he s m' hsm
    rcases List.mem_cons.mp he with rfl | he
    · cases hsm
    · exact react_not_sent (hes e he) s m' hsm

/-- The shifted send buffer also matches the outstanding-octet observer.
The receive entry prunes acknowledged history, including across wrap. -/
theorem sent_before_advancing_go {l : List (CallsEv Msg)} {nm : Nat}
    {c row : conn.Conn Bf Rn} {inc : Inc Msg} {x : Rx} {m : RecvMore} {ack : Nat}
    {V : Nat → UInt8 → Prop} {s : UInt32} {N U : Nat}
    (matched : RowMatchesInc deviceMtu lwB lwE l nm c inc) (four : HasFourTuple c.state)
    (stream : TcpProtoSpec.SendStream.HasIss V inc.agreed inc.proto s N U)
    (before : (sndState inc.agreed inc.proto).una = UInt32.ofNat c.send.una.val)
    (after : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack)
    (issUna : c.send.iss.val ≤ c.send.una.val)
    (synText : c.send.una.val = c.send.iss.val → c.send_buffer.len.val = 0)
    (advancing : c.send.una.val < ack) (inFlight : ack ≤ c.send.max.val)
    (flight : c.send.max.val - c.send.una.val ≤ 1073741826)
    (maxFar : c.send.max.val ≤ seq.FAR.val)
    (finPosition : ∀ at' : U64, c.send.fin = .Sent at' →
      (c.send.una.val ≤ at'.val → at'.val = textStart c + c.send_buffer.len.val) ∧
      (at'.val < c.send.una.val → c.send_buffer.len.val = 0))
    (iss : row.send.iss = c.send.iss) (una : row.send.una.val = ack)
    (maxSeq : row.send.max = c.send.max)
    (length : row.send_buffer.len.val =
      c.send_buffer.len.val - (min ack (finAt c) - textStart c)) :
    HasFourTuple row.state →
    ∀ y : Nat, textStart row ≤ y →
      y < min (textStart row + row.send_buffer.len.val) (row.send.una.val + 2147483648) →
      TcpProtoSpec.sentBefore (procInc inc [Entry.received x m]).agreed
          (procInc inc [Entry.received x m]).proto (UInt32.ofNat y) =
        decide (y < row.send.max.val) := by
  intro _ y low high
  have newStart : textStart row = ack := by unfold textStart; rw [iss, una]; omega
  rw [newStart] at low high
  rw [una] at high
  have highBuffer := Nat.lt_of_lt_of_le high (Nat.min_le_left _ _)
  have highSerial := Nat.lt_of_lt_of_le high (Nat.min_le_right _ _)
  have remaining : 0 < row.send_buffer.len.val := by omega
  -- at SND.UNA = ISS no text is queued (`syn_unacked_no_text`), so nothing remains
  have oldStart : textStart c = c.send.una.val := by
    by_cases hsa : c.send.iss.val < c.send.una.val
    · unfold textStart; omega
    · have h0 := synText (by omega)
      omega
  have ackBeforeFin : ack ≤ finAt c := by
    cases fin : c.send.fin with
    | None | Queued => simp only [finAt, fin]; omega
    | Sent at' =>
      have ⟨position, empty⟩ := finPosition at' fin
      have within : c.send.una.val ≤ at'.val := by
        by_contra wrong
        have emptyNow := empty (by omega)
        omega
      have atEnd := position within
      simp only [finAt, fin] at length ⊢
      rw [oldStart] at length atEnd
      omega
  have highOldBuffer : y < textStart c + c.send_buffer.len.val := by
    rw [Nat.min_eq_left ackBeforeFin, oldStart] at length
    rw [oldStart]
    omega
  rw [proto_procInc]
  change sentBefore inc.agreed (inc.proto ++ [Event.received x] ++ proj []) (UInt32.ofNat y) = _
  simp only [proj, List.filterMap_nil, List.append_nil]
  rw [TcpLayerTopDataProcSnd.sentBefore_snoc_process_open_new_range
      inc.agreed inc.proto x V s N U stream c.send.una.val ack before after
      (by omega) (by omega) y low highSerial]
  by_cases old : y < c.send.una.val + 2147483648
  · rw [maxSeq]
    exact matched.sent_before four y (by rw [oldStart]; omega)
      (Nat.lt_min.mpr ⟨highOldBuffer, old⟩)
  · rw [TcpLayerTopDataProcSnd.sentBefore_false_beyond_half stream before (by omega) (by omega),
      maxSeq, decide_eq_false (by omega)]

#print axioms sent_before_advancing_go

/-- `written_eq` for the row `c'` an ACK left from `c`. `A` is the lifted
ACK; SND.UNA moves to it when `U < A`, and `advance_una_inner` then consumes
`min (min A finAt - textStart) len` octets of the buffer. -/
theorem written_eq_go {l : List (CallsEv Msg)} {nm : Nat} {c c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {x : Rx} {m : RecvMore} {es : List (Entry Msg)} {A : Nat}
    (hm : TcpLayerTopFrame.RowMatchesIncButKarn deviceMtu lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hes : ∀ e ∈ es, ReactEntry e)
    (hsyn : c.send.iss.val < c.send.max.val)
    (hiss_una : c.send.iss.val ≤ c.send.una.val) (hle : c.send.una.val ≤ c.send.max.val)
    (hmax_far : c.send.max.val < seq.FAR.val)
    (hsmb : c.send.max.val ≤ textStart c + c.send_buffer.len.val +
      (match c.send.fin with | .Sent at' => if c.send.una.val ≤ at'.val then 1 else 0 | _ => 0))
    (hfinpos : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' →
      (c.send.una.val ≤ at'.val → at'.val = textStart c + c.send_buffer.len.val) ∧
      (at'.val < c.send.una.val → c.send_buffer.len.val = 0))
    (hA : A ≤ c.send.max.val)
    (hiss' : c'.send.iss = c.send.iss) (hmax' : c'.send.max = c.send.max)
    (huna' : c'.send.una.val = if c.send.una.val < A then A else c.send.una.val)
    (hlen' : c'.send_buffer.len.val =
      if c.send.una.val < A then
        c.send_buffer.len.val - min (min A (finAt c) - textStart c) c.send_buffer.len.val
      else c.send_buffer.len.val) :
    HasFourTuple c'.state →
      written (entries (procInc inc (.received x m :: es)).log) =
        sentNew (procInc inc (.received x m :: es)).agreed
            (entries (procInc inc (.received x m :: es)).log) +
          (textStart c' + c'.send_buffer.len.val - max c'.send.max.val (textStart c')) := by
  intro _
  obtain ⟨hs, hn⟩ := stream_after_burst inc.agreed (entries inc.log) x m es hes
  have hw0 := hm.written_eq hft
  rw [procInc_entries]
  unfold written at hw0 ⊢
  rw [hs]
  change (sendStream (entries inc.log)).length =
    sentNew inc.agreed (entries inc.log ++ .received x m :: es) + _
  rw [hn, hw0]
  congr 1
  have e1 : textStart c' =
      max (if c.send.una.val < A then A else c.send.una.val) (c.send.iss.val + 1) := by
    unfold textStart; rw [huna', hiss']
  have hAF : A ≤ seq.FAR.val := by omega
  rw [hmax', e1, hlen']
  simp only [textStart, finAt] at hsmb hfinpos ⊢
  cases hf : c.send.fin with
  | None =>
    rw [hf] at hsmb
    by_cases h1 : c.send.una.val < A <;>
      simp only [h1, Nat.min_eq_left hAF, ↓reduceIte] at hsmb ⊢ <;> omega
  | Queued =>
    rw [hf] at hsmb
    by_cases h1 : c.send.una.val < A <;>
      simp only [h1, Nat.min_eq_left hAF, ↓reduceIte] at hsmb ⊢ <;> omega
  | Sent at' =>
    rw [hf] at hsmb
    obtain ⟨hp1, hp2⟩ := hfinpos at' hf
    by_cases h1 : c.send.una.val < A <;> by_cases h4 : c.send.una.val ≤ at'.val <;>
      simp only [h1, h4, ↓reduceIte] at hsmb ⊢ <;> omega

/-- A stream holding `L` bytes `f` at `off` holds the `L'` bytes `f'` at
`off'` when the window moved forward by `d` octets. -/
private theorem buf_core (s : List UInt8) (off off' L L' d : Nat) (f f' : Nat → UInt8)
    (h1 : s.length = off + L) (h2 : ∀ k, k < L → s[off + k]? = some (f k))
    (ho : off' = off + d) (hl : L' + d = L) (hb : ∀ k, k < L' → f' k = f (k + d)) :
    s.length = off' + L' ∧ ∀ k, k < L' → s[off' + k]? = some (f' k) := by
  refine ⟨by omega, fun k hk => ?_⟩
  rw [hb k hk, ← h2 (k + d) (by omega)]
  congr 1
  omega

/-- `send_buf_bytes` for the row `c'` an ACK left from `c`; besides
`written_eq_go`'s facts, the bytes the buffer still holds are those after the
consumed octets (`ring_consume`), and without an advance it is unchanged. -/
theorem send_buf_bytes_go {l : List (CallsEv Msg)} {nm : Nat} {c c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {x : Rx} {m : RecvMore} {es : List (Entry Msg)} {A : Nat}
    (hm : TcpLayerTopFrame.RowMatchesIncButKarn deviceMtu lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hes : ∀ e ∈ es, ReactEntry e)
    (hsyn : c.send.iss.val < c.send.max.val)
    (hiss_una : c.send.iss.val ≤ c.send.una.val) (hle : c.send.una.val ≤ c.send.max.val)
    (hmax_far : c.send.max.val < seq.FAR.val)
    (hsmb : c.send.max.val ≤ textStart c + c.send_buffer.len.val +
      (match c.send.fin with | .Sent at' => if c.send.una.val ≤ at'.val then 1 else 0 | _ => 0))
    (hfinpos : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' →
      (c.send.una.val ≤ at'.val → at'.val = textStart c + c.send_buffer.len.val) ∧
      (at'.val < c.send.una.val → c.send_buffer.len.val = 0))
    (hA : A ≤ c.send.max.val)
    (hiss' : c'.send.iss = c.send.iss) (hfin' : c'.send.fin = c.send.fin)
    (huna' : c'.send.una.val = if c.send.una.val < A then A else c.send.una.val)
    (hlen' : c'.send_buffer.len.val =
      if c.send.una.val < A then
        c.send_buffer.len.val - min (min A (finAt c) - textStart c) c.send_buffer.len.val
      else c.send_buffer.len.val)
    (hbytes : ∀ k, k < c'.send_buffer.len.val →
      ringByteAt lwB c'.send_buffer k =
        ringByteAt lwB c.send_buffer
          (k + if c.send.una.val < A then
            min (min A (finAt c) - textStart c) c.send_buffer.len.val else 0)) :
    HasFourTuple c'.state →
      let s := sendStream (entries (procInc inc (.received x m :: es)).log)
      let finAcked : Nat :=
        match c'.send.fin with
        | .Sent at' => if at'.val < c'.send.una.val then 1 else 0
        | _ => 0
      let off := textStart c' - (c'.send.iss.val + 1) - finAcked
      s.length = off + c'.send_buffer.len.val ∧
      ∀ k, k < c'.send_buffer.len.val →
        s[off + k]? = some (ringByteAt lwB c'.send_buffer k) := by
  intro _
  obtain ⟨hs, -⟩ := stream_after_burst inc.agreed (entries inc.log) x m es hes
  obtain ⟨hlen0, hbyte0⟩ := hm.send_buf_bytes hft
  simp only [] at hlen0 hbyte0 ⊢
  rw [procInc_entries, hs]
  have e1 : textStart c' =
      max (if c.send.una.val < A then A else c.send.una.val) (c.send.iss.val + 1) := by
    unfold textStart; rw [huna', hiss']
  have hAF : A ≤ seq.FAR.val := by omega
  rw [hfin', e1, hiss', huna']
  refine buf_core _ _ _ _ _ _ _ _ hlen0 hbyte0 ?_ ?_ hbytes
  · simp only [textStart, finAt] at hsmb hfinpos ⊢
    cases hf : c.send.fin with
    | None =>
      rw [hf] at hsmb
      by_cases h1 : c.send.una.val < A <;>
        simp only [h1, Nat.min_eq_left hAF, ↓reduceIte] at hsmb ⊢ <;> omega
    | Queued =>
      rw [hf] at hsmb
      by_cases h1 : c.send.una.val < A <;>
        simp only [h1, Nat.min_eq_left hAF, ↓reduceIte] at hsmb ⊢ <;> omega
    | Sent at' =>
      rw [hf] at hsmb
      obtain ⟨hp1, hp2⟩ := hfinpos at' hf
      by_cases h1 : c.send.una.val < A <;> by_cases h2 : at'.val < A <;>
        by_cases h3 : at'.val < c.send.una.val <;> by_cases h4 : c.send.una.val ≤ at'.val <;>
        simp only [h1, h2, h3, h4, ↓reduceIte] at hsmb ⊢ <;> omega
  · rw [hlen']
    simp only [textStart, finAt] at hsmb hfinpos ⊢
    cases hf : c.send.fin with
    | None =>
      rw [hf] at hsmb
      by_cases h1 : c.send.una.val < A <;>
        simp only [h1, Nat.min_eq_left hAF, ↓reduceIte] at hsmb ⊢ <;> omega
    | Queued =>
      rw [hf] at hsmb
      by_cases h1 : c.send.una.val < A <;>
        simp only [h1, Nat.min_eq_left hAF, ↓reduceIte] at hsmb ⊢ <;> omega
    | Sent at' =>
      rw [hf] at hsmb
      obtain ⟨hp1, hp2⟩ := hfinpos at' hf
      by_cases h1 : c.send.una.val < A <;> by_cases h4 : c.send.una.val ≤ at'.val <;>
        simp only [h1, h4, ↓reduceIte] at hsmb ⊢ <;> omega

end TcpLayerTopDataGeneralGoAckBuf
