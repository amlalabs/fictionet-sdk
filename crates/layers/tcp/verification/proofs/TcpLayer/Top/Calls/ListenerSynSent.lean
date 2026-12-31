import TcpLayer.Top.Calls.ActiveOpen
import TcpLayer.Top.Calls.DialledRow
import TcpLayer.Top.Calls.SegmentRows
import TcpLayer.Top.Calls.SynOfOpen
import TcpLayer.Top.Join.HoldersSteps
import TcpLayer.Top.Join.NamesGiven

/-! # The row that a listener's SYN goes from

A SYN gets on the record of a name that no active OPEN has in a call that takes nothing (`new_syn`). A row had the name, and the
SYN has its number and goes between its ends. The row was in SYN-RECEIVED then, or the SYN went before. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpProtoSpec.HostCalls.Uniq (isStartPhase phase_eq_start_iff)
open TcpLayerTopInv TcpLayerTopJoin TcpLayerLate TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {s₀ s s' : Tcp M Bf Rn Rw Ow}
  {cs : Nat → List (Inc Msg)} {l es : List TcpSettleEv} {h h' : List LayerEvSettle} {i : Usize} {row : conn.Conn Bf Rn}
  {inc : Inc Msg} {nm : Nat} {tx : Tx}

/-- An open row has the number of each SYN that its connection sent, and its ends. -/
private theorem sent_number (rows : RowsInv mem laws config key cookieKey deviceMtu s cs (project l))
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog (project l)) cs
      (tcpCookieTags cookieKey))
    (active : ActiveRowInc deviceMtu mem laws s cs (project l) i row inc) (sent : tx ∈ txs inc.proto)
    (syn : tx.seg.header.flags.syn = true) :
    endsToPair row.ends = inc.pair ∧ UInt32.ofNat row.send.iss.val = tx.seg.header.seq := by
  obtain ⟨slot, open_, last, matched⟩ := active
  obtain ⟨_, _, _, trace⟩ := (reads.1 _ matched.in_names).2.2.2.2.2.2.2.2 inc (List.mem_of_getLast? last)
  have four : HasFourTuple row.state := by
    cases state : row.state <;> first
      | trivial
      | (rw [(matched.listen_sync state).2.2.1] at sent; cases sent)
  have wf := (rows.slot_wf i row slot).connected four
  have := wf.iss_le_una; have := wf.una_le_next; have := wf.next_le_max
  have past : row.send.iss.val < row.send.max.val := by
    refine (this.trans' (by omega)).lt_of_ne fun unsent => ?_
    have there : tx.seg ∈ ourSyns inc.proto := List.mem_filter.mpr ⟨List.mem_map_of_mem sent, syn⟩
    rw [(matched.unsent_syn_no_syns four unsent.symm).1] at there
    cases there
  exact ⟨matched.pair_eq four, Option.some.inj ((matched.snd_sync four past).1.symm.trans
    (SendStream.syn_seq_iss _ (fun _ => trace.valid_trace.event_ok) tx sent syn))⟩

/-- A connection that took a SYN and has sent none is in SYN-RECEIVED. -/
private theorem received_of_unsent {net : Network} {cfg : LocalConfig} {a : Agreed} {p : List Event}
    (events : ∀ pe ∈ withPrefix p, EventOk net cfg a pe) (known : (peerSyn p).isSome = true) (none_ : ourSyns p = []) :
    phase a p = .synReceived := by
  obtain ⟨-, unacked, -, unfinished, -⟩ := (SendStream.PrivateHelpers.sndOctetsInv_of_eventOk events).1
    (SendStream.iss_none_of_ourSyns_nil p none_)
  simp [phase, established, known, unacked, unfinished]

/-- `log` has no active OPEN of `nm`. -/
def NotDialled (log : List (HostEv Msg)) (nm : Nat) : Prop := ∀ x, .conn nm x ∈ log → ∀ pair, ¬ Dials pair x

theorem NotDialled.undialled {log : List (HostEv Msg)} (passive : NotDialled log nm) (rules : RecordRules log) {cs : Nat → List (Inc Msg)}
    {cookies : Option Cookie.Tag}
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig log cs cookies)
    (named : nm ∈ names log) : Undialled (cs nm) := fun z there t here b route active => by
  obtain ⟨k, at_⟩ := List.mem_iff_getElem?.mp there
  obtain ⟨q, x, -, there, dials⟩ := dials_of_active rules reads named at_ active
  exact passive x (List.mem_of_getElem? there.1) _ dials

theorem new_syn (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h') (plain : cookieKey = none)
    (step : RowsRel mem (SegmentStep s) s s') (held : HoldersKept mem s s')
    (deaf : rxs (ranIn (toHostLog (project es)) nm) = []) (passive : NotDialled (toHostLog (project (l ++ es))) nm) {y : Tagged Msg}
    (inside : y ∈ subLog nm (toHostLog (project es))) {more : SendMore} (sent : y.ev = .entry (.sent tx more))
    (syn : tx.seg.header.flags.syn = true) :
    ∃ i row, SlotSome mem s i row ∧ slotRecordId i row = nm ∧ UInt32.ofNat row.send.iss.val = tx.seg.header.seq ∧
      y.pair = some (endsToPair row.ends) ∧
      (row.incarnation.opened = .Passive ∧ row.incarnation.state = .SynReceived ∨
        ∃ p x r tx₀ more₀, subLog nm (toHostLog (project l)) = p ++ x :: r ∧ x.ev = .entry (.sent tx₀ more₀) ∧
          tx₀.seg.header.flags.syn = true ∧ x.pair = y.pair ∧ tx₀.seg.header.seq = tx.seg.header.seq ∧
          ∀ z ∈ r, ∀ rx, ¬ TakenSyn rx z) := by
  have : NoCookieKey cookieKey := ⟨plain⟩
  obtain ⟨-, _, base, -⟩ := id rel
  obtain ⟨cs, reads, rows, -⟩ := base.witness
  obtain ⟨-, _, base', -⟩ := id rel'
  obtain ⟨cs', reads', rows', -⟩ := base'.witness
  have named' : nm ∈ names (toHostLog (project (l ++ es))) := mem_names_of_conn_mem (Uniq.mem_subLog (by
    rw [project_append, subLog_hostLog_append]; exact List.mem_append_right _ inside))
  have two := CodeRead.of_host base'.only_logged base'.opened reads' rows'.1 named'
  rw [project_append, subLog_hostLog_append] at two
  obtain ⟨some_, c₀, last₀, live₀, known₀, late⟩ := syn_of_open (xs := cs nm) (fun some_ =>
    have named := TcpLayerCookie.mem_names_of_subLog_ne_nil' some_
    ⟨_, _, (sameFor_after config l es deviceMtu).own named ▸
      CodeRead.of_host base.only_logged base.opened reads rows.1 named⟩) two deaf
      (passive.undialled rel'.record_rules reads' named') inside sent syn
  -- The row of that connection, before the call and after it.
  have named := TcpLayerCookie.mem_names_of_subLog_ne_nil' some_
  obtain ⟨i, row, slot, open_, rfl, matched⟩ : ActiveRowOwns deviceMtu mem laws s (project l) nm c₀ := by
    by_contra other
    exact Bool.false_ne_true (live₀.symm.trans (rows.1.closed_inc_ended _ named c₀ (List.mem_of_getLast? last₀) other).1)
  have active : ActiveRowInc deviceMtu mem laws s cs (project l) i row c₀ := ⟨slot, open_, last₀, matched⟩
  obtain ⟨row', slot', step⟩ := step.forth i row slot
  obtain ⟨_, prior, same⟩ := held.back i row' slot'
  obtain rfl := SlotSome.unique slot prior
  have begun : isStartPhase c₀.proto = false ∧ row.state ≠ .Listen ∧ row.state ≠ .SynSent := by
    have := matched.phase_eq
    refine ⟨by unfold isStartPhase; rw [Option.isNone_eq_false_iff.mpr known₀]; rfl, fun listens => ?_, fun dials => ?_⟩ <;>
      simp only [phase, rowPhase, *] at this <;> grind
  have still {state} (is : row'.state = state) (early : state = .Closed ∨ state = .Listen ∨ state = .SynSent) : row.state = state :=
    (step.still (by rw [show row'.incarnation.state = _ from is]; exact early)).trans is
  obtain ⟨c, active', -⟩ := active_of_open rows'.1 slot' fun closed => open_ (still closed (.inl rfl))
  have here : slotRecordId i row' = slotRecordId i row := by unfold slotRecordId; rw [same.generation]
  obtain ⟨sent', ends⟩ := late c (here ▸ active'.2.2.1) (by
    rw [← phase_eq_start_iff c.agreed, active'.2.2.2.phase_eq]
    unfold rowPhase
    cases state : row'.state with
    | Closed => exact (open_ (still state (.inl rfl))).elim
    | Listen => exact (begun.2.1 (still state (.inr (.inl rfl)))).elim
    | SynSent => exact (begun.2.2 (still state (.inr (.inr rfl)))).elim
    | _ => rfl)
  obtain ⟨pair', number'⟩ := sent_number rows'.1 reads' active' sent' syn
  have number := step.number
  simp only [TcpEffect.numbering, Prod.mk.injEq] at number
  obtain ⟨-, -, iss, -, ends'⟩ := number
  have number : UInt32.ofNat row.send.iss.val = tx.seg.header.seq := iss ▸ number'
  have pair : y.pair = some (endsToPair row.ends) := by rw [ends, ← pair']; exact congrArg _ (congrArg _ ends')
  refine ⟨i, row, slot, rfl, number, pair, ?_⟩
  obtain ⟨_, _, _, trace⟩ := (reads.1 _ named).2.2.2.2.2.2.2.2 c₀ (List.mem_of_getLast? last₀)
  have passive₀ : NotDialled (toHostLog (project l)) (slotRecordId i row) := fun x there => passive x (by
    rw [project_append, toHostLog_append]; exact List.mem_append_left _ there)
  have undialled := passive₀.undialled rel.record_rules reads named
  by_cases none_ : ourSyns c₀.proto = []
  · have state : row.state = .SynReceived := by
      have phases := matched.phase_eq.symm.trans (received_of_unsent (fun _ => trace.valid_trace.event_ok) known₀ none_)
      unfold rowPhase at phases
      cases state : row.state <;> simp [state] at phases <;> grind
    exact .inl ⟨(matched.syn_recv_passive state).mp (passive_of_undialled trace (undialled c₀ (List.mem_of_getLast? last₀))), state⟩
  obtain ⟨seg, before⟩ := List.exists_mem_of_ne_nil _ none_
  obtain ⟨p, x, r, tx₀, more₀, split, is, rfl, ends₀, untaken⟩ := untaken_after_syn
    (.of_host base.only_logged base.opened reads rows.1 named) undialled last₀
    (TcpLayerCookie.own_rebuilt_false_keyless reads named (List.mem_of_getLast? last₀)) before
  obtain ⟨among, syn₀⟩ := List.mem_filter.mp before
  obtain ⟨tx₁, sent₁, same⟩ := List.mem_map.mp among
  obtain ⟨pair₀, number₀⟩ := sent_number rows.1 reads active sent₁ (same ▸ syn₀)
  exact .inr ⟨p, x, r, tx₀, more₀, split, is, syn₀, ends₀.trans (pair₀ ▸ pair.symm), (same ▸ number₀).symm.trans number, untaken⟩

end TcpTop
