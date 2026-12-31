import TcpLayer.Inv.TopInv.LogOwes
import TcpLayer.Lemmas.Late.HostCodeRead
import TcpLayer.Top.Calls.SynHeldBack
import TcpLayer.Top.Calls.SynOfOpen
import TcpLayer.Top.Join.RecordDialled

/-! # What was owed when the connection of a SYN opened

A connection that sends a SYN opened before it, for the pair of the SYN (`opening_of_syn`). No reset of an ABORT was owed for that
pair then (`LogOwes`), so the log says which replies were owed (`owed_at_opening`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq
open TcpLayerTopInv TcpLayerTopJoin TcpLayerLate

set_option autoImplicit false

namespace TcpTop

/-- The last of the entries that meet a condition. -/
private theorem last_of_mem {α : Type} {is : α → Bool} {l : List α} (some_ : ∃ x ∈ l, is x = true) :
    ∃ a x b, l = a ++ x :: b ∧ is x = true ∧ ∀ y ∈ b, is y = false := by
  induction l using List.reverseRecOn with
  | nil => obtain ⟨_, no, _⟩ := some_; cases no
  | append_singleton l y ih =>
    cases here : is y with
    | true => exact ⟨l, y, [], rfl, here, fun _ no => nomatch no⟩
    | false =>
      obtain ⟨a, x, b, rfl, there, none_⟩ := ih (by simpa [here, or_and_right, exists_or] using some_)
      exact ⟨a, x, b ++ [y], by simp, there, by simpa [or_imp, forall_and, here] using none_⟩

section Record

variable {Secret Message : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {log : List (HostEv Message)}
  {cs : Nat → List (Inc Message)} {cookies : Option Cookie.Tag} {nm : Nat}

/-- A connection takes no active OPEN over from the one before it. -/
private theorem undialled_carried (reads : HostReads cfgOf secret 0 tcpEndpointConfig log cs cookies) (inside : nm ∈ names log)
    (code : CodeRead (ownConfig cfgOf nm) secret 0 (subLog nm log) (cs nm) (hostStaleOffer log cs nm) (hostHandedOff log cs nm))
    {k : Nat} {c : Inc Message} (place : (cs nm)[k]? = some c) (t : Nat) (here : Option Address) (b : Bool)
    (route : Option (List Nat)) : .user t (.openActive here b route) ∉ entries c.carried := by
  have record := code.reads
  intro there
  cases k with
  | zero => rw [(first_of_recReads record place).2] at there; cases there
  | succ k =>
    obtain ⟨d, before⟩ : ∃ d, (cs nm)[k]? = some d :=
      ⟨_, List.getElem?_eq_getElem (Nat.lt_of_succ_lt (List.getElem?_eq_some_iff.mp place).1)⟩
    obtain ⟨_, ⟨-, next, carried⟩, -⟩ := follows_at none _ k _ c record.2.1 before place
    rcases starts_anew record code.stays code.cleanListen place with start | start <;> simp only [start] at carried next
    · rw [carried] at there; cases there
    have member := List.mem_of_getElem? before
    obtain ⟨_, _, split⟩ := List.append_of_mem member
    obtain ⟨-, passive, -⟩ := TcpLayerTopRecoverable.listen_start_facts reads inside split
      (TcpLayerTopRecoverable.carried_not_ended reads inside d member) (next.resolve_right nofun).symm
    rw [carried, listenCarried_eq, Uniq.entries_append] at there
    refine (List.mem_append.mp there).elim (fun there => ?_) (undialled_settings _ _ _ _ _)
    have whole {e} (part : e ∈ entries (startPrefix d.agreed d.log)) : e ∈ entries d.log := by
      obtain ⟨_, is⟩ := startPrefix_prefix d.agreed d.log
      rw [← is, Uniq.entries_append]; exact List.mem_append_left _ part
    have first {t c} (there : .user t c ∈ entries d.log) := open_events_first record code.openFirst code.passiveFirst k d before _
      (user_entry_mem (rebuilt_call_not_mem record before) there)
    refine Bool.false_ne_true (passive.symm.trans (active_of_opened there fun t' w other => ?_).2)
    obtain ⟨_, one, is⟩ := first (whole there) rfl
    obtain ⟨_, two, is'⟩ := first (whole other) rfl
    cases one.symm.trans two
    exact nomatch is.trans is'.symm

/-- **The connection that sends a SYN opened before it, for the pair of the SYN.** -/
theorem opening_of_syn (reads : HostReads cfgOf secret 0 tcpEndpointConfig log cs cookies) (inside : nm ∈ names log)
    (code : CodeRead (ownConfig cfgOf nm) secret 0 (subLog nm log) (cs nm) (hostStaleOffer log cs nm) (hostHandedOff log cs nm))
    {p r : List (Tagged Message)} {x : Tagged Message} {tx : Tx} {more : SendMore} (split : subLog nm log = p ++ x :: r)
    (sent : x.ev = .entry (.sent tx more)) (syn : tx.seg.header.flags.syn = true) :
    ∃ pair a y b, x.pair = some pair ∧ p = a ++ y :: b ∧ opens nm (.host (.conn nm y)) = true ∧ NamesPair pair y ∧
      ∀ z ∈ b, opens nm (.host (.conn nm z)) = false := by
  have record := code.reads
  rw [split] at record
  obtain ⟨front, c, back, bs, later, whole, own, before, -, shows⟩ := sender record sent
  have place : (cs nm)[front.length]? = some c := by simp [whole]
  obtain ⟨net, across, -, trace⟩ := record.2.2.2.2.2.2.2.2 c (List.mem_of_getElem? place)
  have cut : entries c.log = (entries c.carried ++ entries bs) ++ .sent tx more :: entries later := by
    unfold Conn.log; rw [own, Uniq.entries_append, Uniq.entries_append, List.append_assoc]; rfl
  obtain ⟨p₀, p₁, rfl, sizes, events⟩ := List.map_eq_append_iff.mp before
  have undialled := undialled_carried reads inside code place
  have some_ : ∃ y ∈ p₁, opens nm (.host (.conn nm y)) = true := by
    have onRecord {v} (there : v ∈ bs) : ∃ y ∈ p₁, y.ev = v := List.mem_map.mp (events ▸ there)
    by_cases dialled : ∃ t here b route, .user t (.openActive here b route) ∈ entries c.carried ++ entries bs
    · obtain ⟨t, here, b, route, there⟩ := dialled
      have there := (List.mem_append.mp there).resolve_left (undialled t here b route)
      obtain ⟨⟨_, _, _⟩, member, rfl⟩ := onRecord (user_entry_mem (fun no => rebuilt_call_not_mem record place
        (List.mem_append_right _ (own ▸ List.mem_append_left _ no))) there)
      exact ⟨_, member, beq_self_eq_true nm⟩
    · have undialled t here b route (there : .user t (.openActive here b route) ∈ entries c.carried ++ entries bs) : False :=
        dialled ⟨t, here, b, route, there⟩
      obtain ⟨rx, m, taken, initial, process⟩ := taken_before (cut ▸ trace) undialled syn
      have quiet := List.filterMap_eq_nil_iff.mp (carried_quiet code.reads code.stays code.cleanListen place)
      obtain ⟨v, there, is⟩ := TcpLayerReceiveGives.mem_entries.mp
        ((List.mem_append.mp taken).resolve_left fun carried => nomatch quiet _ carried)
      obtain ⟨⟨_, _, v⟩, member, rfl⟩ := onRecord there
      refine ⟨_, member, ?_⟩
      cases v with
      | rebuilt => cases List.mem_singleton.mp is; exact beq_self_eq_true nm
      | entry =>
        cases List.mem_singleton.mp is
        obtain ⟨early, late, front⟩ := List.append_of_mem taken
        rw [cut, front, List.append_assoc, List.cons_append] at trace
        have unheard : (peerSyn (proj early)).isNone = true := by
          by_contra known
          exact nomatch initial.symm.trans (TcpLayerCalls.untaken_after_heard trace (Option.isSome_iff_ne_none.mpr (by simpa using known)) process)
        have passive : openedActively early = false := Bool.eq_false_iff.mpr fun active =>
          have ⟨t, here, b, route, there⟩ := active_mem active
          undialled t here b route (front ▸ List.mem_append_left _ there)
        have marked := ((trace.syn_requires_open _ (Uniq.mem_prefixes_split _ _ _)).2 unheard (Bool.and_eq_true_iff.mp initial).1 process).1
        simp [opens, initial, process, marked, passive]
      | _ => simp [entries] at is
  obtain ⟨a, y, b, rfl, opened, once⟩ := last_of_mem some_
  refine ⟨c.pair, p₀ ++ a, y, b, shows, by simp, opened, ⟨?_, fun t here b route is => ?_⟩, once⟩
  · obtain ⟨d, in_, tag⟩ := record.2.2.2.2.2.2.2.1 (p₀.length + a.length) y (by simp)
    rw [whole, TcpLayerTopRecoverable.incAt_append] at in_
    have count : p₀.length = TcpLayerTopRecoverable.total front := by
      simpa [TcpLayerTopRecoverable.total] using congrArg List.length sizes
    have room : a.length < c.own.length := by
      have := congrArg List.length events
      rw [own]; simp at this ⊢; omega
    rw [ite_eq_right (by omega), count, Nat.add_sub_cancel_left, incAt, ite_eq_left room] at in_
    exact Option.some.inj in_ ▸ tag
  · have there : .user t (.openActive (some here) b route) ∈ entries c.log := by
      rw [cut]
      refine List.mem_append_left _ (List.mem_append_right _ (TcpLayerReceiveGives.mem_entries.mpr
        ⟨.entry (.user t (.openActive (some here) b route)), ?_, List.mem_singleton_self _⟩))
      rw [← events]; exact List.mem_map.mpr ⟨y, by simp, is⟩
    obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp there
    exact ((trace.open_ok.1 i t _ at_).1 here (.inl ⟨b, route, rfl⟩)).1.symm.trans (TcpLayerTopRecoverable.network_localAddress across)

end Record

section Calls

variable {Message : Type} {nm : Nat}

theorem conn_of_opens {e : CallsEv Message} (opened : opens nm e = true) : ∃ y, e = .host (.conn nm y) := by
  unfold opens at opened
  split at opened <;> first | cases opened | (simp at opened; simp [opened])

/-- Where a record has the event that opens its connection, the calls' log has it alone. -/
private theorem split_calls {l : List (CallsEv Message)} {a b : List (Tagged Message)} {y : Tagged Message}
    (refused : ∀ t n pair x m tx more, .connRstOwe t n pair x m tx more ∈ l → x.d.action ≠ .process)
    (opened : opens nm (.host (.conn nm y)) = true) (split : subLog nm (toHostLog l) = a ++ y :: b) :
    ∃ before since, l = before ++ .host (.conn nm y) :: since ∧ subLog nm (toHostLog since) = b := by
  induction l generalizing a with
  | nil => simp [toHostLog, subLog] at split
  | cons e l ih =>
    rw [← List.singleton_append, toHostLog_append, subLog_append] at split
    rcases List.append_eq_append_iff.mp split with ⟨a', -, rest⟩ | ⟨more, here, rest⟩
    · obtain ⟨before, since, rfl, is⟩ := ih (fun _ _ _ _ _ _ _ inside => refused _ _ _ _ _ _ _ (List.mem_cons_of_mem _ inside)) rest
      exact ⟨e :: before, since, rfl, is⟩
    cases more with
    | nil =>
      obtain ⟨before, since, rfl, is⟩ := ih (a := []) (fun _ _ _ _ _ _ _ inside => refused _ _ _ _ _ _ _ (List.mem_cons_of_mem _ inside)) rest.symm
      exact ⟨e :: before, since, rfl, is⟩
    | cons z more =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj rest
      have alone : e = .host (.conn nm y) := by
        have inside := mem_subLog (here ▸ List.mem_append_right a List.mem_cons_self)
        cases e with
        | host => exact congrArg _ (List.mem_singleton.mp inside).symm
        | connRstOwe _ _ _ x =>
          have other := refused _ _ _ x _ _ _ List.mem_cons_self
          simp only [toHostLog, List.mem_cons, HostEv.conn.injEq, List.not_mem_nil, or_false] at inside
          rcases inside with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [opens, other] at opened
        | _ =>
          simp [toHostLog] at inside
          all_goals repeat' obtain inside | inside := inside
          all_goals simp_all [opens]
      subst alone
      obtain ⟨-, rfl⟩ : a = [] ∧ more = [] := by simpa [toHostLog, subLog, List.singleton_eq_append_iff] using here
      exact ⟨[], l, rfl, rfl⟩

end Calls

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {h : List LayerEvSettle}

/-- **What is left, when a SYN goes, of the replies that were owed when its connection opened.** -/
theorem TcpRel.owed_at_opening (rel : TcpRel mem laws config key cookieKey deviceMtu s log h) {done later : List TcpSettleEv}
    {nm : Nat} {x : Tagged Msg} {tx : Tx} {more : SendMore} (split : log = done ++ .base (.host (.conn nm x)) :: later)
    (sent : x.ev = .entry (.sent tx more)) (syn : tx.seg.header.flags.syn = true) :
    ∃ pair old, x.pair = some pair ∧ OwedAtOpening (project done) nm pair old := by
  obtain ⟨-, _, base⟩ := rel
  obtain ⟨cs, reads, rows, -⟩ := base.1.witness
  have cut : project log = project done ++ .host (.conn nm x) :: project later := by rw [split, project_append]; rfl
  have named : nm ∈ names (toHostLog (project log)) := by
    exact mem_names_of_conn_mem (x := x) (by rw [cut, toHostLog_append]; exact List.mem_append_right _ List.mem_cons_self)
  have code := CodeRead.of_host base.1.toRel.only_logged base.1.toRel.opened reads rows.1 named
  obtain ⟨pair, a, y, b, shows, parts, opened, itsPair, once⟩ := opening_of_syn reads named code
    (p := subLog nm (toHostLog (project done))) (r := subLog nm (toHostLog (project later))) (by
      rw [cut, toHostLog_append, subLog_append]; simp [toHostLog, subLog]) sent syn
  obtain ⟨before, since, front, after⟩ := split_calls (fun t n pair x m tx more inside => by
    obtain ⟨early, late, is⟩ := List.append_of_mem inside
    exact base.1.clock_inv.log_owes.last early _ (late ++ .host (.conn nm _) :: project later) (by
      rw [cut, is, List.append_assoc]; rfl)) opened parts
  refine ⟨pair, ?_⟩
  obtain ⟨_, owes, -⟩ := base.1.toRel.host_queue.owed_match
  rw [cut, owedState_append] at owes
  obtain ⟨now, state, -⟩ := Option.bind_eq_some_iff.mp owes
  have start := state
  rw [front, owedState_append] at start
  obtain ⟨owed, was, -⟩ := Option.bind_eq_some_iff.mp start
  have last : AnswersLast before (.host (.conn nm y)) :=
    base.1.clock_inv.log_owes.last before _ _ (by rw [cut, front, List.append_assoc]; rfl)
  have here : OwedAtOpening (before ++ [.host (.conn nm y)]) nm pair owed.replies := by
    refine ⟨before, _, [], owed, owed, [], rfl, opened, fun _ no => (nomatch no), was, last opened itsPair was, ?_, (List.append_nil _).symm, .refl _⟩
    rw [owedState_append, was]; rfl
  obtain ⟨old, kept, -⟩ := here.grows (es := since) (by rw [List.append_assoc, List.singleton_append, ← front]; exact state) fun e there => by
    refine Bool.eq_false_iff.mpr fun again => ?_
    obtain ⟨z, rfl⟩ := conn_of_opens again
    have inside : z ∈ b := after ▸ TcpLayerCookie.mem_subLog_of_conn_mem' (toHostLog_mem there (List.mem_singleton_self _))
    exact Bool.false_ne_true ((once z inside).symm.trans again)
  exact ⟨old, shows, by rwa [List.append_assoc, List.singleton_append, ← front] at kept⟩

end TcpTop
