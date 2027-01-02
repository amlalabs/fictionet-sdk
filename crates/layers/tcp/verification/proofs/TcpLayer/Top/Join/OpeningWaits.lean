import TcpLayer.Inv.TopInv.ActiveOfOpen
import TcpLayer.Lemmas.Queue.ChosenEntry
import TcpLayer.Lemmas.Queue.OwedAfter
import TcpLayer.Lemmas.Queue.SynPasses
import TcpLayer.Top.Calls.OpeningOfRow
import TcpLayer.Top.Join.ConnectionsStay
import TcpLayer.Top.Join.NothingOpens

/-! # What was owed when a connection opened goes before its segments

`OpeningWaits mem s log`: of each connection, the replies between its two sockets that were owed when it opened are marked
(`Owed::goes_first`) for as long as they are in the queue and the peer has not acknowledged its SYN. Its segments wait for marked
replies (`Tcp::row_waits`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopJoin TcpLayerTopRowsInvPlus
open TcpEffect (QueueStays)

set_option autoImplicit false

namespace TcpLayerTopInv

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s next : Tcp M Bf Rn Rw Ow} {log es : List (CallsEv Msg)} {h xs : List LayerEv} {ends : conn.Ends} {n : Nat}

/-- A reply that stays in its place keeps its mark. -/
theorem GoFirst.stays (first : GoFirst mem s ends n) (ring : OwedRing (owedLaw laws) s) (stays : QueueStays mem s next)
    (few : n ≤ s.owed_len.val) : GoFirst mem next ends n := by
  intro places k item read below at_ its
  cases Library.ok_inj (((owedLaw laws).as_ref _).symm.trans read)
  obtain ⟨old, prior⟩ := ring.some k
  obtain ⟨_, -, same⟩ := stays _ ring
  obtain ⟨mark, at_'⟩ := same k (below.trans_le few) old prior
  cases Option.some.inj (at_'.symm.trans at_)
  exact Bool.or_eq_true_iff.mpr (.inl (first ((owedLaw laws).as_ref _) below prior its))

theorem GoFirst.fewer (first : GoFirst mem s ends n) {m : Nat} (few : m ≤ n) : GoFirst mem s ends m :=
  fun _ _ _ read below => first read (below.trans_le few)

/-- Before the first call there is no connection. -/
theorem OpeningWaits.start (initial : TcpTopInvPlus mem laws config key cookieKey deviceMtu s [] h) : OpeningWaits mem s [] := by
  intro _ _ slot four _
  obtain ⟨_, -, rows, -⟩ := initial.witness
  obtain ⟨_, active, -⟩ := active_of_open rows.1 slot fun closed => by rw [closed] at four; exact four
  cases active.in_names

/-- A connection whose SYN is not acknowledged was one whose SYN was not. -/
theorem _root_.TcpLayerTopJoin.Continues.begins {cs : Nat → List (Inc Msg)}
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs log) {i : Usize} {old row : conn.Conn Bf Rn}
    (slot : SlotSome mem s i old) (same : Continues old row) (begins : ¬ TcpEffect.SynAnswered row) :
    ¬ TcpEffect.SynAnswered old := fun answered => by
  by_cases early : old.state = .SynSent ∨ old.state = .SynReceived
  · exact answered.ne' (congrArg UScalar.val ((rows.syn_una_iss_sync i old slot same.was).1 early))
  · obtain ⟨open_, listen⟩ := (paired_iff _).mpr same.was
    exact begins ((same.forward ⟨open_, listen, not_or.mp early⟩).2 answered)

/-- A connection that stays, and that the step does not open, keeps what waits at its opening. -/
theorem OpeningWaits.stays (waits : OpeningWaits mem s log)
    (before : TcpTopInvPlus mem laws config key cookieKey deviceMtu s log h) (runs : ∃ st, owedState (log ++ es) = some st)
    (stays : QueueStays mem s next) {i : Usize} {old row : conn.Conn Bf Rn} (prior : SlotSome mem s i old)
    (same : Continues old row) (begins : ¬ TcpEffect.SynAnswered row)
    (once : ∀ e ∈ es, opens (slotRecordId i row) e = false) :
    ∃ old, OwedAtOpening (log ++ es) (slotRecordId i row) (endsToPair row.ends) old ∧ GoFirst mem next row.ends old.length := by
  obtain ⟨_, _, rows, -⟩ := before.witness
  obtain ⟨queued, opened, first⟩ := waits prior same.was (same.begins rows.1 prior begins)
  have id_ : slotRecordId i row = slotRecordId i old := by unfold slotRecordId; rw [same.named]
  rw [id_] at once ⊢
  obtain ⟨left, opened', fewer⟩ := opened.grows runs.choose_spec once
  rw [same.ends]
  exact ⟨left, opened', (first.stays before.clock_inv.owed_ring stays (opened.within before.host_queue)).fewer fewer⟩

/-- **A step that opens no connection and takes no reply from the queue.** -/
theorem OpeningWaits.kept (waits : OpeningWaits mem s log) (before : TcpTopInvPlus mem laws config key cookieKey deviceMtu s log h)
    (runs : ∃ st, owedState (log ++ es) = some st) (once : ∀ e ∈ es, ∀ nm, opens nm e = false) (stays : QueueStays mem s next)
    (rows : ConnectionsStay mem s next) : OpeningWaits mem next (log ++ es) := by
  intro i row slot four begins
  obtain ⟨old, prior, same⟩ := rows slot four
  exact waits.stays before runs stays prior same begins fun e inside => once e inside _

/-- What a step from `s` to `next`, with the events `es`, makes of the connection that `row` holds. It was there and they do
not open it,
or they open it and what is owed for its pair is marked. -/
def OpenedBy (mem : memory.Memory M Bf Rn Rw Ow) (s next : Tcp M Bf Rn Rw Ow) (log es : List (CallsEv Msg)) (i : Usize)
    (row : conn.Conn Bf Rn) : Prop :=
  (∃ old, SlotSome mem s i old ∧ Continues old row) ∧ (∀ e ∈ es, opens (slotRecordId i row) e = false) ∨
    ∃ old, OwedAtOpening (log ++ es) (slotRecordId i row) (endsToPair row.ends) old ∧ GoFirst mem next row.ends old.length

/-- Everything that is owed for the pair of the connection is marked. -/
theorem OpenedBy.of_first (before : TcpTopInvPlus mem laws config key cookieKey deviceMtu s log h)
    (after : TcpTopInvPlus mem laws config key cookieKey deviceMtu next (log ++ es) (h ++ xs)) {i : Usize} {row : conn.Conn Bf Rn}
    (slot : SlotSome mem next i row) (four : HasFourTuple row.state) (first : GoFirst mem next row.ends next.owed_len.val) :
    OpenedBy mem s next log es i row :=
  have ⟨⟨old, opened⟩, _⟩ := TcpTop.opening_of_step before after slot four
  .inr ⟨old, opened, first.fewer (opened.within after.host_queue)⟩

/-- **A step that opens connections and takes no reply from the queue.** -/
theorem OpeningWaits.opened (waits : OpeningWaits mem s log)
    (before : TcpTopInvPlus mem laws config key cookieKey deviceMtu s log h) (runs : ∃ st, owedState (log ++ es) = some st)
    (stays : QueueStays mem s next) (logged : ∀ {i row}, SlotSome mem next i row → HasFourTuple row.state →
      ¬ TcpEffect.SynAnswered row → OpenedBy mem s next log es i row) : OpeningWaits mem next (log ++ es) := by
  intro i row slot four begins
  obtain ⟨⟨old, prior, same⟩, once⟩ | opened := logged slot four begins
  · exact waits.stays before runs stays prior same begins once
  · exact opened

/-- A step that logs nothing. -/
theorem OpeningWaits.of_same_log (waits : OpeningWaits mem s log)
    (before : TcpTopInvPlus mem laws config key cookieKey deviceMtu s log h) (stays : QueueStays mem s next)
    (rows : ConnectionsStay mem s next) : OpeningWaits mem next log := by
  have same := log.append_nil
  exact same ▸ waits.kept before (same.symm ▸ before.host_queue.owed_match.imp fun _ => And.left) (List.forall_mem_nil _) stays rows

/-- A step that takes neither a segment nor an active OPEN, and no reply from the queue. -/
theorem OpeningWaits.quiet (waits : OpeningWaits mem s log) (before : TcpTopInvPlus mem laws config key cookieKey deviceMtu s log h)
    (after : TcpTopInvPlus mem laws config key cookieKey deviceMtu next (log ++ es) (h ++ xs)) (none_ : ∀ x ∈ xs, ¬ MayOpen x)
    (stays : QueueStays mem s next) (rows : ConnectionsStay mem s next) : OpeningWaits mem next (log ++ es) :=
  waits.kept before (after.host_queue.owed_match.imp fun _ => And.left) (nothing_opens before after none_) stays rows

/-- A reply that leaves takes its place with it. -/
private theorem GoFirst.taken (first : GoFirst mem s ends n)
    (queue : TcpEffect.OwedTaken (owedLaw laws) s next.owed next.owed_start next.owed_len) {m : Nat} (few : m ≤ n)
    (inside : m ≤ next.owed_len.val) (fewer : (TcpEffect.chosenOwed s).val < n → m < n) : GoFirst mem next ends m := by
  intro places k item read below at_
  cases Library.ok_inj (((owedLaw laws).as_ref _).symm.trans read)
  exact first ((owedLaw laws).as_ref _) (by split <;> omega) ((queue.others k (below.trans_le inside)).symm.trans at_)

/-- **A segment that leaves, or is refused.** -/
theorem OpeningWaits.owed_after (waits : OpeningWaits mem s log)
    (before : TcpTopInvPlus mem laws config key cookieKey deviceMtu s log h)
    (after : TcpTopInvPlus mem laws config key cookieKey deviceMtu next (log ++ es) (h ++ xs)) (none_ : ∀ x ∈ xs, ¬ MayOpen x)
    (owed : OwedAfter laws s next log es) (rows : ConnectionsStay mem s next) : OpeningWaits mem next (log ++ es) := by
  cases owed with
  | stays stays => exact waits.quiet before after none_ stays rows
  | @taken st _ state state' left queue =>
    intro i row slot four begins
    obtain ⟨old, prior, same⟩ := rows slot four
    obtain ⟨_, _, held, -⟩ := before.witness
    obtain ⟨_, opened, first⟩ := waits prior same.was (same.begins held.1 prior begins)
    have id_ : slotRecordId i row = slotRecordId i old := by unfold slotRecordId; rw [same.named]
    rw [id_, same.ends]
    obtain ⟨_, state₀, size, -⟩ := before.host_queue.owed_match
    cases Option.some.inj (state.symm.trans state₀)
    obtain ⟨_, state₁, size₁, -⟩ := after.host_queue.owed_match
    cases Option.some.inj (state'.symm.trans state₁)
    have inside : (TcpEffect.chosenOwed s).val < st.replies.length := by
      by_contra past
      rw [left, List.eraseIdx_of_length_le (not_lt.mp past)] at size₁
      have := queue.fewer
      omega
    obtain ⟨_, opened', few, fewer⟩ := opened.taken state state'
        (fun e here => nothing_opens before after none_ e here _) inside left
    exact ⟨_, opened', first.taken queue few (opened'.within after.host_queue) fewer⟩

end TcpLayerTopInv
