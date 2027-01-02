import TcpLayer.Lemmas.RouteFree
import TcpLayer.Lemmas.Handshake.Open.Helpers
import TcpLayer.Lemmas.Late.HostCodeRead
import TcpLayer.Inv.TopInv.ActiveOfOpen
import TcpLayer.Top.Calls.LastOpening
import TcpLayer.Top.Calls.OwnerBefore

/-! # Where the connection of a row opened

`opening_of_step`: a connection that a row holds after a step was there before the step, and the step's events do not open
it, or one of them opens it. Either way the log says what was owed for its pair when it opened. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopJoin TcpLayerLate TcpLayerReceiveGives

set_option autoImplicit false

namespace TcpTop

section Record

variable {Message Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {tl : List (Tagged Message)}
  {zs : List (Inc Message)} {s : Inc Message → Nat → List (Option Bool)} {h : Inc Message → Bool} {c : Inc Message}

/-- A connection log has an OPEN, and its last one is passive or active. -/
theorem passive_or_active (r : CodeRead cfgOf secret tolPpm tl zs s h) (inside : c ∈ zs)
    (begun : c.start.isReopened = false → (entries c.log).any Entry.openCall = true) :
    openedPassively (entries c.log) = true ∨ activeOpen c.log = true := by
  obtain ⟨k, place⟩ := List.mem_iff_getElem?.mp inside
  obtain ⟨e, there, opens⟩ := List.any_eq_true.mp (begun (by
    rcases starts_anew r.reads r.stays r.cleanListen place with start | start <;> rw [start] <;> rfl))
  have both : lastCall (entries c.log) (fun | .openPassive _ => some true | .openActive .. => some false | _ => none) =
      (lastCall (entries c.log) (fun | .openActive .. => some true | .openPassive _ => some false | _ => none)).map not := by
    unfold lastCall
    rw [← List.head?_map, List.map_filterMap]
    congr 2
    funext e
    cases e with
    | user _ call => cases call <;> rfl
    | _ => rfl
  rw [show openedPassively (entries c.log) = (_ == some true) from congrArg (· == some true) both]
  unfold activeOpen
  cases last : lastCall (entries c.log) (fun | .openActive .. => some true | .openPassive _ => some false | _ => none) with
  | some active => cases active <;> simp
  | none =>
    have none_ := List.filterMap_eq_nil_iff.mp (List.head?_eq_none_iff.mp last) e (List.mem_reverse.mpr there)
    cases e with
    | user _ call =>
      cases call with
      | openActive | openPassive => cases none_
      | _ => cases opens
    | _ => cases opens

/-- A connection that does not listen has begun. -/
theorem begun_of_unlistening (r : CodeRead cfgOf secret tolPpm tl zs s h) (inside : c ∈ zs) (live : ended c.proto = false)
    (begun : c.start.isReopened = false → (entries c.log).any Entry.openCall = true) (deaf : listening (entries c.log) = false) :
    HasBegun (entries c.log) := by
  obtain ⟨_, _, _, trace⟩ := r.reads.2.2.2.2.2.2.2.2 c inside
  by_cases left : isStartPhase (proj (entries c.log)) = false
  · exact begun_of_left (post := []) (by rw [List.append_nil]; exact trace) left
  refine .inl (active_mem ((passive_or_active r inside begun).resolve_left fun passive => ?_))
  have start : (peerSyn (proj (entries c.log))).isNone = true ∧ (ourSyns (proj (entries c.log))).isEmpty = true := by
    simpa [isStartPhase] using left
  refine Bool.false_ne_true (deaf.symm.trans ?_)
  unfold listening
  rw [show ended (proj (entries c.log)) = false from live, start.1, start.2]
  simp only [Bool.not_false, Bool.and_true]
  exact passive

/-- An opening names one pair, where an active OPEN gives its local address. -/
theorem pair_of_opening {nm : Nat} {y : Tagged Message} {p q : Lookup.Pair Address} (opened : opens nm (.host (.conn nm y)) = true)
    (given : ∀ t b route, y.ev ≠ .entry (.user t (.openActive none b route))) (one : NamesPair p y) (two : NamesPair q y) :
        p = q := by
  obtain ⟨⟨-, shows, -, dials⟩, here⟩ := one
  obtain ⟨⟨only_, -, -, dials'⟩, here'⟩ := two
  obtain ⟨_, asks, ev⟩ := y
  unfold opens at opened
  split at opened
  · next t from_ b route is =>
    cases is
    cases from_ with
    | none => exact (given _ _ _ rfl).elim
    | some from_ =>
      match asks, dials, dials' with
      | some (.active _ _), ⟨port, remote⟩, ⟨port', remote'⟩ =>
        obtain ⟨⟨_, _⟩, _⟩ := p
        obtain ⟨⟨_, _⟩, _⟩ := q
        cases port; cases remote; cases port'; cases remote'
        cases here _ _ _ _ rfl; cases here' _ _ _ _ rfl
        rfl
  · next is => cases is; exact only_ _ (shows rfl)
  · next is => cases is; exact only_ _ (shows rfl)
  · cases opened

end Record

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s next : Tcp M Bf Rn Rw Ow} {log es : List (CallsEv Msg)} {h h' : List LayerEv}

/-- **A connection after a step has an opening in the log. It was there before the step, or an event of the step opens it.** -/
theorem opening_of_step (before : TcpTopInvPlus mem laws config key cookieKey deviceMtu s log h)
    (after : TcpTopInvPlus mem laws config key cookieKey deviceMtu next (log ++ es) h') {i : Usize} {row : conn.Conn Bf Rn}
    (slot : SlotSome mem next i row) (four : HasFourTuple row.state) :
    (∃ old, OwedAtOpening (log ++ es) (slotRecordId i row) (endsToPair row.ends) old) ∧
      ((∃ old, SlotSome mem s i old ∧ HasFourTuple old.state ∧ row.generation = old.generation ∧ row.ends = old.ends) ∧
          (∀ e ∈ es, opens (slotRecordId i row) e = false) ∨
        ∃ e ∈ es, opens (slotRecordId i row) e = true) := by
  obtain ⟨_, reads, rows, -⟩ := after.witness
  obtain ⟨c, active, -⟩ := active_of_open rows.1 slot (by intro closed; rw [closed] at four; exact four)
  have named := active.in_names
  have two := CodeRead.of_host after.only_logged after.opened reads rows.1 named
  have inside := List.mem_of_getLast? active.2.2.1
  obtain ⟨front, whole⟩ := List.getLast?_eq_some_iff.mp active.2.2.1
  have begun : HasBegun (entries c.carried ++ entries c.own) := Uniq.entries_append c.carried c.own ▸
    begun_of_unlistening two inside active.2.2.2.not_ended (begun_of_match active.2.2.2 active.2.1)
      (active.2.2.2.listening_eq.trans (by cases state : row.state <;> first | rfl | (rw [state] at four; exact four.elim)))
  obtain ⟨a, y, b, parts, opened, its, ⟨u, w, sizes, own⟩, once⟩ := opening_of_begun reads named two whole
      (List.append_nil _).symm begun
    (List.append_nil _).symm (by rw [two.reads.2.2.2.2.2.1, whole]; simp)
  obtain ⟨first, since, split, rest⟩ := split_calls (fun t n pair x m tx more there => by
    obtain ⟨early, late, is⟩ := List.append_of_mem there
    exact after.clock_inv.log_owes.last early _ late is) opened parts
  have alone := unopened_of_record (rest ▸ once)
  have parted : (∃ mid, first = log ++ mid ∧ es = mid ++ .host (.conn (slotRecordId i row) y) :: since) ∨
      ∃ mid, log = first ++ .host (.conn (slotRecordId i row) y) :: mid ∧ since = mid ++ es := by
    rcases List.append_eq_append_iff.mp split with new | ⟨mid, was, new⟩
    · exact .inl new
    · cases mid with
      | nil => exact .inl ⟨[], by simpa using was.symm, new.symm⟩
      | cons e mid => obtain ⟨rfl, rfl⟩ := List.cons.inj new; exact .inr ⟨mid, was, rfl⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨_, state, -⟩ := after.host_queue.owed_match
    rw [split] at state ⊢
    exact owedAtOpening_of_split (after.clock_inv.log_owes.last _ _ _ split) state opened
      (active.2.2.2.pair_eq four ▸ its) alone
  rcases parted with ⟨mid, rfl, new⟩ | ⟨mid, was, rfl⟩
  · exact .inr ⟨_, by simp [new], opened⟩
  refine .inl ⟨?_, fun e there => alone e (List.mem_append_right _ there)⟩
  -- The connection was there: its record had the opening.
  rw [toHostLog_append, TcpLayerTopRecoverable.subLog_append] at rest parts two
  rw [← rest, ← List.cons_append, ← List.append_assoc] at parts
  have had := List.append_cancel_right parts
  obtain ⟨_, reads₀, rows₀, -⟩ := before.witness
  have named₀ : slotRecordId i row ∈ names (toHostLog log) :=
    TcpLayerCookie.mem_names_of_subLog_ne_nil' (by rw [had]; simp)
  have one := CodeRead.of_host before.only_logged before.opened reads₀ rows₀.1 named₀
  obtain ⟨c₀, last₀, live₀, -, tag, own₀⟩ := owner_before one two whole
    active.2.2.2.not_ended had opened sizes own
  have inside₀ := List.mem_of_getLast? last₀
  obtain ⟨j, old, slot₀, open₀, id₀, matched₀⟩ : ActiveRowOwns deviceMtu mem laws s log (slotRecordId i row) c₀ := by
    by_contra other
    exact Bool.false_ne_true (live₀.symm.trans (rows₀.1.closed_inc_ended _ named₀ c₀ inside₀ other).1)
  obtain rfl : j = i := congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj id₀)
  have four₀ : HasFourTuple old.state := by
    cases state : old.state with
    | Closed => exact (open₀ state).elim
    | Listen =>
      -- A listener has no opening on its record.
      obtain ⟨-, -, none_, -, only_, -⟩ := matched₀.listen_sync state
      rcases dials_or_shows opened with ⟨t, here, b, route, is⟩ | shows
      · cases only_ _ (mem_entries.mpr ⟨_, List.mem_append_right _ (is ▸ own₀), List.mem_singleton_self _⟩)
      · obtain ⟨early, late, own₀⟩ := List.append_of_mem own₀
        rw [Conn.proto, Conn.log, own₀, ← List.singleton_append] at none_
        simp only [Uniq.entries_append, proj_append, List.append_eq_nil_iff] at none_
        exact shows none_.2.2.1
    | _ => trivial
  refine ⟨old, slot₀, four₀, (congrArg fictionet_interface_streams.tcp.TcpName.generation (tcpNameId_inj id₀)).symm, ?_⟩
  refine TcpLayerTopHandshakeOpen.endsToPair_inj ((active.2.2.2.pair_eq four).trans (Eq.trans ?_ (matched₀.pair_eq four₀).symm))
  refine pair_of_opening opened (fun t b route is => ?_) its
    (namesPair_of_own (one.reads.2.2.2.2.2.2.2.2 c₀ inside₀) own₀ tag)
  exact TcpLayerTopRouteFree.noWildOpen_of_kept after.kept.below after.kept.above reads named c inside t b route
    (mem_entries.mpr ⟨_, List.mem_append_right _ (is ▸ own ▸ List.mem_append_right _ List.mem_cons_self),
        List.mem_singleton_self _⟩)

end TcpTop
