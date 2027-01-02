import TcpLayer.Lemmas.Handshake.Icmp.ReportLesson
import TcpLayer.Lemmas.Late.SameEvents
import TcpLayer.Lemmas.Readings.InFlight
import TcpLayer.Top.Calls.HeedsIcmp
import TcpLayer.Top.Calls.OpeningOfRow

/-! # No half-open connection outlasts the error that ends it

`HeedsErrors`: `HeedsIcmp` of each such connection. A step in which no ICMP error comes keeps it (`HeedsErrors.kept`), and one that
comes ends the connection, or it quotes no segment in flight (`HeedsErrors.of_error`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq
open TcpLayerTopHandshakeIcmpLesson (arrive_finds)
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopJoin TcpLayerLate TcpLayerTopHandshakeArriveDispatch

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {s s' : Tcp M Bf Rn Rw Ow}
  {l es : List (CallsEv Msg)} {h h' xs : List LayerEv} {i : Usize} {old row : conn.Conn Bf Rn}

/-- A connection of whose record the step says nothing is as it was. -/
private theorem HeedsIcmp.untold (rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (rel' : TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ es) h')
    (prior : SlotSome mem s i old) (slot : SlotSome mem s' i row) (same : row.generation = old.generation)
    (four₀ : HasFourTuple old.state) (state : row.incarnation.state = .SynReceived)
    (heeds : old.incarnation.state = .SynReceived → HeedsIcmp l (slotRecordId i old) old)
    (none_ : subLog (slotRecordId i row) (toHostLog es) = []) :
    HeedsIcmp (l ++ es) (slotRecordId i row) row := by
  have here : slotRecordId i old = slotRecordId i row := by unfold slotRecordId; rw [same]
  have record : subLog (slotRecordId i row) (toHostLog (l ++ es)) = subLog (slotRecordId i row) (toHostLog l) ++
      subLog (slotRecordId i row) (toHostLog es) := by
    rw [toHostLog_append, TcpLayerTopRecoverable.subLog_append]
  intro t e last fatal quotes
  rw [none_, List.append_nil] at record
  -- The record is as before, and so is what it says of the segments in flight.
  have four : HasFourTuple row.state := by rw [show row.state = _ from state]; trivial
  obtain ⟨_, reads₀, rows₀, -⟩ := rel.witness
  obtain ⟨_, reads, rows, -⟩ := rel'.witness
  obtain ⟨c₀, active₀, -⟩ := active_of_open rows₀.1 prior fun closed => by rw [closed] at four₀; exact four₀
  obtain ⟨c, active, -⟩ := active_of_open rows.1 slot (by rw [show row.state = _ from state]; nofun)
  have flight := (inFlight_iff rows.1 active four e).mpr quotes
  have one := CodeRead.of_host rel.only_logged rel.opened reads₀ rows₀.1 active₀.in_names
  have two := CodeRead.of_host rel'.only_logged rel'.opened reads rows.1 active.in_names
  rw [record] at two
  have last₀ := active₀.2.2.1
  rw [here] at one last₀
  have holds {s cs l i} {row : conn.Conn Bf Rn} {inc} (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0
      tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey)) (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
      (active : ActiveRowInc deviceMtu mem laws s cs l i row inc) (four : HasFourTuple row.state) : tcbsOf inc ≠ [] := by
    rw [← Uniq.recordAt_tcbs (reads.1 _ active.in_names) active.2.2.1, recordAt_tcb reads rows active.1 four]; simp
  have events : c₀.proto = c.proto := same_events one.reads two.reads one.stays one.cleanReopen one.cleanListen two.cleanListen
    one.openFirst one.passiveFirst last₀ active.2.2.1 (.inl (holds reads₀ rows₀.1 active₀ four₀))
    (.inl (holds reads rows.1 active four))
  have state₀ : old.incarnation.state = .SynReceived := by
    have phase := active₀.2.2.2.phase_eq.symm.trans
      ((Uniq.phase_eq _ _ (by rw [events]; exact .refl _)).trans active.2.2.2.phase_eq)
    unfold rowPhase at phase
    rw [show row.state = _ from state] at phase
    revert phase
    cases found : old.state <;> simp <;> first | exact found | (split <;> simp)
  exact heeds state₀ t e (here ▸ record ▸ last) fatal ((inFlight_iff rows₀.1 active₀ four₀ e).mp
    ((TcpLayerAcceptance.seqInFlight_protoRel (by rw [events]; exact .refl _) e).trans flight))

/-- The last event of the record is of the step, where the step adds any. -/
private theorem last_of_step {nm : Nat} {v : Ev Msg} (some_ : subLog nm (toHostLog es) ≠ [])
    (last : ((subLog nm (toHostLog (l ++ es))).map Tagged.ev).getLast? = some v) :
    ∃ x, (subLog nm (toHostLog (l ++ es))).getLast? = some x ∧ x ∈ subLog nm (toHostLog es) ∧ x.ev = v := by
  rw [List.getLast?_map, Option.map_eq_some_iff] at last
  obtain ⟨x, last, is⟩ := last
  refine ⟨x, last, ?_, is⟩
  rw [toHostLog_append, TcpLayerTopRecoverable.subLog_append, List.getLast?_append_of_ne_nil _ some_] at last
  exact List.mem_of_getLast? last

section Pairs

/-- Logs with no events of their own keep the pair. -/
private theorem pair_of_quiet : ∀ {zs : List (Inc Msg)} {z c : Inc Msg}, PairsLinked (z :: zs) →
    (zs.map fun c => c.own).flatten = [] → (z :: zs).getLast? = some c → c.pair = z.pair
  | [], _, _, _, _, last => by cases last; rfl
  | w :: zs, z, c, linked, none_, last => by
    rw [List.map_cons, List.flatten_cons, List.append_eq_nil_iff] at none_
    exact (pair_of_quiet linked.2 none_.2 (by simpa using last)).trans (linked.1.resolve_right fun fresh => fresh.2 none_.1)

/-- The last event of a record is of the pair that the record is for then. -/
private theorem pair_of_last : ∀ {zs : List (Inc Msg)} {c d : Inc Msg} {k : Nat}, PairsLinked zs → zs.getLast? = some c →
    (zs.map fun c => c.own).flatten.length = k + 1 → incAt zs k = some d → c.pair = d.pair
  | [], _, _, _, _, last, _, _ => nomatch last
  | z :: zs, c, d, k, linked, last, len, at_ => by
    unfold incAt at at_
    rw [List.map_cons, List.flatten_cons, List.length_append] at len
    split at at_
    · cases at_
      exact pair_of_quiet linked (List.eq_nil_of_length_eq_zero (by omega)) last
    · cases zs with
      | nil => cases at_
      | cons w zs => exact pair_of_last linked.2 (by simpa using last) (by omega) at_

end Pairs

/-- The host reads such an error as a hard one. -/
private theorem reads_hard {e : fictionet_interface_datagrams.Errored (Slice U8)}
    (fatal : TcpLayerHandshakeStays.Fatal (tcpErroredOf e)) :
    icmp.reading (DatagramsEffect.erroredMessageOf e) (tcpErroredOf e).ipv6 = ok .Hard := by
  obtain ⟨hard, other⟩ := fatal
  have kind : (tcpErroredOf e).type = (DatagramsEffect.erroredMessageOf e).kind.val := rfl
  have code : (tcpErroredOf e).code = (DatagramsEffect.erroredMessageOf e).code.val := rfl
  unfold IcmpError.hard at hard
  rw [kind, code] at hard
  rw [code] at other
  refine (TcpEffect.reading_effect ..).mpr ?_
  cases v6 : (tcpErroredOf e).ipv6 <;> simp only [v6, ite_true, Bool.false_eq_true, ite_false, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, false_or, true_or] at hard other
  · exact .hardV4 (UScalar.eq_of_val_eq hard.1) ((hard.2.resolve_right other).imp UScalar.eq_of_val_eq UScalar.eq_of_val_eq)
  · exact .hardV6 (UScalar.eq_of_val_eq hard.1) (hard.2.imp UScalar.eq_of_val_eq UScalar.eq_of_val_eq)

/-- An ICMP error in the log is one that came. -/
private theorem error_came {nm : Nat} {x : Tagged Msg} (inside : x ∈ subLog nm (toHostLog es)) {t : Nat} {e : IcmpError Msg}
    (is : x.ev = .entry (.icmp t e)) : .icmp e ∈ es.flatMap CallsEv.below := by
  obtain ⟨c, member, here⟩ := mem_subLog_hostLog inside
  refine List.mem_flatMap.mpr ⟨c, member, ?_⟩
  cases c with
  | host c =>
    cases c with
    | conn n y =>
      obtain rfl : x = y := by grind [toHostLog, subLog]
      simp [CallsEv.below, HostEv.below, Tagged.below, TcpProtoSpec.Ev.below, is, hostBelowToCalls]
    | _ => grind [toHostLog, subLog]
  | _ => grind [toHostLog, subLog]

/-- An ICMP error on the record is one that crossed. -/
private theorem error_of_took {done : List LayerEv} {e : IcmpError Msg} (inside : .icmp e ∈ tookBelow tcpReading done xs) :
    ∃ proto err, .below (.Upward (.Error proto err)) ∈ xs ∧ e = tcpErroredOf err := by
  induction xs generalizing done with
  | nil => cases inside
  | cons x xs ih =>
    rcases List.mem_append.mp inside with here | there
    · cases x with
      | below b => cases b with
        | Upward u => cases u with
          | Error proto err => exact ⟨proto, err, .head _, by simpa [tcpReading] using here⟩
          | _ => simp [tcpReading] at here
        | _ => simp [tcpReading] at here
      | unsent why => cases why <;> exact nomatch List.mem_singleton.mp here
      | _ => simp [tcpReading] at here
    · obtain ⟨proto, err, found, is⟩ := ih there
      exact ⟨proto, err, .tail _ found, is⟩

/-- Of each connection being opened, the record's last event is no error that ends it. -/
def HeedsErrors (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (log : List (CallsEv Msg)) : Prop :=
  ∀ ⦃i row⦄, SlotSome mem s i row → row.incarnation.state = .SynReceived → HeedsIcmp log (slotRecordId i row) row

/-- The records of which the step says something end with no such error, where each one that came quotes no segment in flight. -/
private theorem HeedsErrors.step (heeds : HeedsErrors mem s l) (rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (rel' : TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ xs))
    (came : ∀ {i row proto e x t}, .below (.Upward (.Error proto e)) ∈ xs → SlotSome mem s' i row →
      row.incarnation.state = .SynReceived → (subLog (slotRecordId i row) (toHostLog (l ++ es))).getLast? = some x →
      x.ev = .entry (.icmp t (tcpErroredOf e)) → TcpLayerHandshakeStays.Fatal (tcpErroredOf e) → ¬ Quotes row (tcpErroredOf e)) :
    HeedsErrors mem s' (l ++ es) := by
  intro i row slot state
  by_cases none_ : subLog (slotRecordId i row) (toHostLog es) = []
  · obtain ⟨⟨old, prior, four₀, same, -⟩, -⟩ | ⟨e, inside, opened⟩ :=
      (opening_of_step rel rel' slot (by rw [show row.state = _ from state]; trivial)).2
    · exact .untold rel rel' prior slot same four₀ state (heeds prior) none_
    · exact (Bool.false_ne_true ((unopened_of_record (by rw [none_]; exact List.forall_mem_nil _) e inside).symm.trans opened)).elim
  · intro t e last fatal
    obtain ⟨x, final, inside, is⟩ := last_of_step none_ last
    have below := rel'.kept.below
    rw [List.flatMap_append, rel.kept.below, tookBelow_append] at below
    have there : _ ∈ es.flatMap (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).below :=
      error_came inside is
    rw [List.append_cancel_left below] at there
    obtain ⟨proto, err, crossed, rfl⟩ := error_of_took there
    exact came crossed slot state final is fatal

/-- **A step in which no ICMP error comes.** -/
theorem HeedsErrors.kept (heeds : HeedsErrors mem s l) (rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (rel' : TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ xs))
    (none_ : ∀ proto e, .below (.Upward (.Error proto e)) ∉ xs) : HeedsErrors mem s' (l ++ es) :=
  heeds.step rel rel' fun crossed => (none_ _ _ crossed).elim

/-- **The arrival of an ICMP error** ends a half-open connection that it is for, where it quotes a segment in flight. -/
theorem HeedsErrors.of_error (heeds : HeedsErrors mem s l) {now : U64} {proto : U8}
    {e : fictionet_interface_datagrams.Errored (Slice U8)} {answer}
    (rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (rel' : TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ [.below (.Upward (.Error proto e))]))
    (run : (tcpTakes mem).arrive s now (.Upward (.Error proto e)) = ok (answer, s'))
    (stay : ∀ ⦃i row⦄, SlotSome mem s' i row → HasFourTuple row.state → ∃ old, SlotSome mem s i old ∧ HasFourTuple old.state ∧
      row.ends = old.ends ∧ (TcpEffect.Synchronized old.incarnation.state → TcpEffect.Synchronized row.incarnation.state)) :
    HeedsErrors mem s' (l ++ es) := by
  refine heeds.step rel rel' fun {i row _ _ x t} crossed slot state final is fatal quotes => ?_
  cases List.mem_singleton.mp crossed
  have four : HasFourTuple row.state := by rw [show row.state = _ from state]; trivial
  obtain ⟨old, prior, four₀, ends, forward⟩ := stay slot four
  -- The error quotes the pair of the row.
  obtain ⟨_, reads₀, rows₀, -⟩ := rel.witness
  obtain ⟨_, reads, rows, -⟩ := rel'.witness
  obtain ⟨c, active, -⟩ := active_of_open rows.1 slot (by rw [show row.state = _ from state]; nofun)
  have record := reads.1 _ active.in_names
  obtain ⟨k, len⟩ := Nat.exists_eq_succ_of_ne_zero fun none_ => List.ne_nil_of_mem (List.mem_of_getLast? final)
      (List.eq_nil_of_length_eq_zero none_)
  obtain ⟨d, at_, tag⟩ := record.2.2.2.2.2.2.2.1 k x (by rw [List.getLast?_eq_getElem?, len] at final; exact final)
  have paired := pair_of_last record.2.2.1 active.2.2.1 (by rw [← record.2.2.2.2.2.1, List.length_map, len]) at_
  obtain ⟨j, there⟩ := List.mem_iff_getElem?.mp (mem_of_mem_subLog (List.mem_of_getLast? final))
  have rule := reads.2.1 j _ there
  simp only [EvOk, is] at rule
  obtain ⟨_, six, quoted, -, pairs⟩ := rule
  obtain rfl := pairs _ (tag.2.1 (by rw [is]; rfl))
  have quoted : icmpQuotedPair (tcpErroredOf e) = some (endsToPair old.ends) := by
    rw [quoted, ← paired, ← ends]; exact congrArg some (active.2.2.2.pair_eq four).symm
  cases arrive_finds laws (rows₀.1.count_ok.imp fun _ is => is.1) run with
  | nothing _ unmatched => exact unmatched six i old prior four₀ quoted
  | row j found number pos slot₀ four' its lift _ ended =>
    obtain rfl : j = i := by_contra fun other => rows₀.1.unique_tcb j i found old other slot₀ prior four' four₀
      (TcpLayerTopHandshakeOpen.endsToPair_inj (Option.some.inj (its.pair.symm.trans quoted)))
    obtain rfl := SlotSome.unique slot₀ prior
    have opening : found.incarnation.state = .SynSent ∨ found.incarnation.state = .SynReceived := by
      by_contra past
      refine (forward ⟨fun closed => ?_, fun listens => ?_, not_or.mp past⟩).2.2.2 state
      · rw [show found.state = _ from closed] at four₀; exact four₀
      · rw [show found.state = _ from listens] at four₀; exact four₀
    rcases ended (reads_hard fatal) opening row slot with closed | listens | ⟨rfl, outside⟩
    · cases closed.symm.trans state
    · cases listens.symm.trans state
    obtain ⟨c₀, active₀, -⟩ := active_of_open rows₀.1 prior (by rw [show row.state = _ from state]; nofun)
    exact outside ((TcpLayerAcceptance.seqInFlight_iff rows₀.1 active₀ four its.sequence lift).mp
      ((inFlight_iff rows₀.1 active₀ four _).mpr quotes))

end TcpTop
