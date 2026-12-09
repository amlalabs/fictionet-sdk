import TcpLayer.Inv.PathRetry.Frame

/-! # The path retry across segments that carry no position

A segment of ours with no data, SYN or FIN (a pure ACK, a window update) or
an <RST> is no transmission of any position: `lastTxOf` skips it and no
`CutBacks.unsent` clause reads it. `Inert` names a log extension whose
segments of ours are all of that kind. A step that keeps the flight table,
SND.UNA, SND.MAX, the sent FIN and the MSS, and logs only such segments,
received segments and timers, keeps `RowPathRetry` once every position from
SND.UNA to SND.MAX is still outstanding in the new log
(`RowPathRetry.inert`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv
open TcpLayerTopHandshakeIcmpSpecs (FlightAtWireCut FlightDataHistory flightDataHeaderLen)

set_option autoImplicit false

namespace TcpLayerPathRetry

variable {B E Message : Type}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- Every segment of ours in `es` occupies no position or is an <RST>. -/
def Inert (es : List (Entry Message)) : Prop :=
  ∀ e ∈ es, ∀ z m, e = .sent z m → z.seg.segLen = 0 ∨ z.seg.header.flags.rst = true

theorem Inert.of_unsent {es : List (Entry Message)} (unsent : ∀ e ∈ es, ∀ z m, e ≠ .sent z m) :
    Inert es :=
  fun e member z m same => (unsent e member z m same).elim

theorem Inert.nil : Inert ([] : List (Entry Message)) := fun _ member => by cases member

theorem Inert.append {es fs : List (Entry Message)} (first : Inert es) (second : Inert fs) :
    Inert (es ++ fs) := by
  intro e member
  rcases List.mem_append.mp member with inFirst | inSecond
  · exact first e inFirst
  · exact second e inSecond

/-- A segment that occupies no position or is an <RST> is no transmission of `y`. -/
theorem not_stream_occupies {a : Agreed} {p : List Event} {z : Tx} {y : UInt32}
    (inert : z.seg.segLen = 0 ∨ z.seg.header.flags.rst = true) :
    (streamSend a p z.seg && occupies z.seg y) = false := by
  rcases inert with empty | reset
  · have none : occupies z.seg y = false := by
      unfold occupies inRange32
      rw [empty]
      cases SerialArithmetic.distance SerialArithmetic.tcpBits z.seg.header.seq.toNat y.toNat <;> simp
    rw [none, Bool.and_false]
  · have none : streamSend a p z.seg = false := by
      unfold streamSend
      rw [reset]
      rfl
    rw [none, Bool.false_and]

/-- Inert entries leave every last transmission as it was. -/
theorem lastTxOf_append_inert (a : Agreed) (tr es : List (Entry Message)) (y : UInt32)
    (inert : Inert es) :
    lastTxOf a (tr ++ es) y = lastTxOf a tr y := by
  induction es using List.reverseRecOn with
  | nil => simp
  | append_singleton es e ih =>
    rw [← List.append_assoc, lastTxOf_snoc,
      ih (fun e' he' => inert e' (List.mem_append_left _ he'))]
    cases e with
    | sent z m =>
      have kind := inert _ (List.mem_append_right _ (List.mem_singleton_self _)) z m rfl
      simp only [not_stream_occupies kind]
      rfl
    | _ => rfl

/-- Later inert entries keep a reduction's backing. -/
theorem CutBacks.append_inert {agreed : Agreed} {tr es : List (Entry Message)} {j limit : Nat}
    {y : UInt32} (backed : CutBacks agreed tr j limit y) (within : j ≤ tr.length)
    (inert : Inert es) :
    CutBacks agreed (tr ++ es) j limit y := by
  refine ⟨by rw [List.take_append_of_le_length within]; exact backed.cut, ?_⟩
  intro k z m after _ entry stream
  by_cases old : k < tr.length
  · rw [List.getElem?_append_left old] at entry
    rw [List.take_append_of_le_length old.le] at stream
    exact backed.unsent k z m after old entry stream
  · rw [List.getElem?_append_right (Nat.le_of_not_lt old)] at entry
    have kind := inert _ (List.mem_of_getElem? entry) z m rfl
    have none := not_stream_occupies (a := agreed) (p := proj ((tr ++ es).take k)) (y := y) kind
    rw [stream, Bool.true_and] at none
    exact none

/-- The frame of `ArmedAt` across inert entries. -/
theorem ArmedAt.frame_inert {law : PoolProofs.Lawful eR eM} {before after : conn.Conn B E}
    {agreed : Agreed} {tr es : List (Entry Message)} {j limit : Nat}
    (armed : ArmedAt law before agreed tr j limit)
    (tracked : after.flight = before.flight)
    (una : before.send.una.val ≤ after.send.una.val)
    (mss : after.agreed.send_mss = before.agreed.send_mss)
    (fin : ∀ at_ : U64, after.send.fin = .Sent at_ → before.send.fin = .Sent at_)
    (inert : Inert es)
    (unconfirmed : ∀ e ∈ es, ∀ t n, e ≠ .wire (.pathMtuConfirmed t n)) :
    ArmedAt law after agreed (tr ++ es) j limit := by
  have inside := armed.index_lt
  obtain ⟨t, entry⟩ := armed.reduced
  refine ⟨⟨t, by rw [List.getElem?_append_left inside]; exact entry⟩, ?_, ?_, ?_, ?_⟩
  · intro k t' n after _ confirmed
    by_cases old : k < tr.length
    · rw [List.getElem?_append_left old] at confirmed
      exact armed.unconfirmed k t' n after old confirmed
    · rw [List.getElem?_append_right (Nat.le_of_not_lt old)] at confirmed
      exact unconfirmed _ (List.mem_of_getElem? confirmed) t' n rfl
  · rw [mss]
    exact armed.budget
  · intro pos low selectable
    rw [tracked, mss] at selectable
    exact (armed.data pos (una.trans low) selectable).append_inert inside.le inert
  · intro pending at_ sent low
    rw [tracked] at pending
    exact (armed.fin pending at_ (fin at_ sent) (una.trans low)).append_inert inside.le inert

/-- The frame of `RowPathRetry` across inert entries: the table, the send
positions and the MSS are kept, a FIN the new row has sent the old row had
sent, and every position from SND.UNA to SND.MAX is still outstanding in the
new log. -/
theorem RowPathRetry.inert_of_fin {law : PoolProofs.Lawful eR eM} {before after : conn.Conn B E}
    {agreed : Agreed} {tr es : List (Entry Message)}
    (retry : RowPathRetry law before agreed tr)
    (tracked : after.flight = before.flight)
    (una : after.send.una = before.send.una) (max : after.send.max = before.send.max)
    (fin : ∀ at_ : U64, after.incarnation.send.fin = .Sent at_ →
      before.incarnation.send.fin = .Sent at_)
    (mss : after.agreed.send_mss = before.agreed.send_mss)
    (outstanding : ∀ pos : Nat, after.send.una.val ≤ pos → pos < after.send.max.val →
      TcpProtoSpec.outstanding (sndState agreed (proj (tr ++ es))) (UInt32.ofNat pos) = true)
    (inert : Inert es)
    (unconfirmed : ∀ e ∈ es, ∀ t n, e ≠ .wire (.pathMtuConfirmed t n)) :
    RowPathRetry law after agreed (tr ++ es) := by
  refine ⟨⟨outstanding, ?_, ?_⟩, by rw [tracked]; exact retry.marked, ?_,
    by rw [tracked, max]; exact retry.pending⟩
  · intro i pos indexed fromUna
    rw [tracked] at indexed ⊢
    rw [una] at fromUna
    intro group low high
    rw [lastTxOf_append_inert agreed tr es _ inert]
    exact retry.history.dataLast i pos indexed fromUna low high
  · intro at_ sent low stored
    have sent' := fin at_ sent
    rw [una] at low
    rw [tracked] at stored ⊢
    rw [lastTxOf_append_inert agreed tr es _ inert]
    exact retry.history.finLast at_ sent' low stored
  · intro active
    rw [tracked] at active
    obtain ⟨j, limit, armed⟩ := retry.armed active
    exact ⟨j, limit, armed.frame_inert tracked (by rw [una]) mss fin inert unconfirmed⟩

/-- The frame of `RowPathRetry` across inert entries: the table, the send
positions, the sent FIN and the MSS are kept, and every position from
SND.UNA to SND.MAX is still outstanding in the new log. -/
theorem RowPathRetry.inert {law : PoolProofs.Lawful eR eM} {before after : conn.Conn B E}
    {agreed : Agreed} {tr es : List (Entry Message)}
    (retry : RowPathRetry law before agreed tr)
    (tracked : after.flight = before.flight)
    (una : after.send.una = before.send.una) (max : after.send.max = before.send.max)
    (fin : after.incarnation.send.fin = before.incarnation.send.fin)
    (mss : after.agreed.send_mss = before.agreed.send_mss)
    (outstanding : ∀ pos : Nat, after.send.una.val ≤ pos → pos < after.send.max.val →
      TcpProtoSpec.outstanding (sndState agreed (proj (tr ++ es))) (UInt32.ofNat pos) = true)
    (inert : Inert es)
    (unconfirmed : ∀ e ∈ es, ∀ t n, e ≠ .wire (.pathMtuConfirmed t n)) :
    RowPathRetry law after agreed (tr ++ es) :=
  retry.inert_of_fin tracked una max (fun at_ sent => fin ▸ sent) mss outstanding inert unconfirmed

/-- The frame of `RowPathRetry` across inert entries that leave the send
state of the log as it was: the outstanding positions are the old ones. -/
theorem RowPathRetry.inert_snd {law : PoolProofs.Lawful eR eM} {before after : conn.Conn B E}
    {agreed : Agreed} {tr es : List (Entry Message)}
    (retry : RowPathRetry law before agreed tr)
    (tracked : after.flight = before.flight)
    (una : after.send.una = before.send.una) (max : after.send.max = before.send.max)
    (fin : ∀ at_ : U64, after.incarnation.send.fin = .Sent at_ →
      before.incarnation.send.fin = .Sent at_)
    (mss : after.agreed.send_mss = before.agreed.send_mss)
    (snd : sndState agreed (proj (tr ++ es)) = sndState agreed (proj tr))
    (inert : Inert es)
    (unconfirmed : ∀ e ∈ es, ∀ t n, e ≠ .wire (.pathMtuConfirmed t n)) :
    RowPathRetry law after agreed (tr ++ es) :=
  retry.inert_of_fin tracked una max fin mss
    (fun pos low high => by
      rw [snd]
      rw [una] at low
      rw [max] at high
      exact retry.history.outstanding pos low high)
    inert unconfirmed

end TcpLayerPathRetry
