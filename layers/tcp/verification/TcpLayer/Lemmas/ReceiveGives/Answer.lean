import TcpLayer.Lemmas.Cookie.OwnRebuilt
import TcpLayer.Lemmas.ReceiveGives.Quiet
import TcpLayer.Top.Join.SettleSpec

/-! # From the answer of a RECEIVE to the event of the log

`received_event`: events of the log that took one RECEIVE from above and nothing from below, and gave the answer
"received", hold the RECEIVE of the name with the octets of the answer. The other events of the name before it are
quiet: none is an arrival, for one takes a segment from below, and none is a call.

`no_receive_event`: where no RECEIVE of the name was taken from above, the log has none of it. -/

open Aeneas Aeneas.Std fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpLayerReceiveGives

/-- An event that a connection of the host has is of one event of its calls. -/
private theorem event_of_host {l : List (CallsEv Msg)} {nm : Nat} {x : Tagged Msg}
    (member : .conn nm x ∈ toHostLog l) : ∃ c ∈ l, .conn nm x ∈ toHostLog [c] := by
  induction l with
  | nil => cases member
  | cons c l ih =>
    rw [← List.singleton_append, toHostLog_append] at member
    rcases List.mem_append.mp member with here | later
    · exact ⟨c, List.mem_cons_self, here⟩
    · obtain ⟨c', inside, there⟩ := ih later
      exact ⟨c', List.mem_cons_of_mem _ inside, there⟩

/-- An event of a connection that is a call comes from an event that took one from above. -/
private theorem quiet_of_nothing_above {c : CallsEv Msg} (none_ : c.above = []) {nm : Nat} {x : Tagged Msg}
    (member : .conn nm x ∈ toHostLog [c]) : x.ev.above = [] := by
  cases c with
  | host e =>
    obtain rfl := List.mem_singleton.mp member
    exact List.map_eq_nil_iff.mp none_
  | abortOwe | release => cases none_
  | pathLimited nm' pair t limit tx more lost =>
    cases lost <;> simp only [toHostLog, List.mem_cons, HostEv.conn.injEq, List.not_mem_nil, or_false, ite_true,
      Bool.false_eq_true, ite_false, List.append_nil] at member
    · rcases member with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl
    · rcases member with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl
  | unsentSeg nm' pair tx more reason lost =>
    cases lost
    · cases member
    · cases List.mem_singleton.mp member; rfl
  | _ =>
    simp only [toHostLog, List.mem_cons, HostEv.conn.injEq, List.not_mem_nil, or_false, reduceCtorEq] at member
    all_goals first
      | (rcases member with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl)
      | (rcases member with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl)
      | (obtain ⟨-, rfl⟩ := member; rfl)

/-- An arrival of a connection comes from an event that took one from below. -/
private theorem no_arrival_of_nothing_below {c : CallsEv Msg} (none_ : c.below = []) {nm : Nat} {x : Tagged Msg}
    (member : .conn nm x ∈ toHostLog [c]) {p : Lookup.Pair Address} (pair : x.pair = some p) {r : Rx} {m : RecvMore} :
    x.ev ≠ .entry (.received r m) := by
  intro is
  cases c with
  | host e =>
    obtain rfl := List.mem_singleton.mp member
    simp [CallsEv.below, HostEv.below, Tagged.below, is, TcpProtoSpec.Ev.below, pair] at none_
  | connRstOwe => cases none_
  | pathLimited nm' pair t limit tx more lost => cases none_
  | unsentSeg nm' pair tx more reason lost =>
    cases lost
    · cases member
    · cases List.mem_singleton.mp member; cases is
  | release t nm' closes =>
    cases closes <;> simp only [toHostLog, List.mem_cons, HostEv.conn.injEq, List.not_mem_nil, or_false, ite_true,
      Bool.false_eq_true, ite_false, List.append_nil] at member
    · obtain ⟨-, rfl⟩ := member; cases is
    · rcases member with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> cases is
  | _ =>
    simp only [toHostLog, List.mem_cons, HostEv.conn.injEq, List.not_mem_nil, or_false, reduceCtorEq] at member
    all_goals first
      | (rcases member with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> cases is)
      | (obtain ⟨-, rfl⟩ := member; cases is)

private theorem one_of_flatMap {A B : Type} {f : A → List B} {b : B} :
    ∀ {l : List A}, l.flatMap f = [b] →
      ∃ l₁ a l₂, l = l₁ ++ a :: l₂ ∧ f a = [b] ∧ (∀ x ∈ l₁, f x = []) ∧ l₂.flatMap f = []
  | [], is => nomatch is
  | a :: l, is => by
    rw [List.flatMap_cons] at is
    cases here : f a with
    | nil =>
      rw [here, List.nil_append] at is
      obtain ⟨l₁, a', l₂, rfl, one, none_, rest⟩ := one_of_flatMap is
      exact ⟨a :: l₁, a', l₂, rfl, one, List.forall_mem_cons.mpr ⟨here, none_⟩, rest⟩
    | cons c rest =>
      rw [here] at is
      obtain ⟨rfl, nil⟩ := List.cons.inj is
      obtain ⟨rfl, nil⟩ := List.append_eq_nil_iff.mp nil
      exact ⟨[], a, l, rfl, here, (fun _ h => nomatch h), nil⟩

private theorem mem_project {es : List TcpSettleEv} {c : CallsEv Msg} (member : c ∈ project es) :
    .base c ∈ es ∨ ∃ t nm, c = .flushAbort t nm := by
  obtain ⟨e, inside, is⟩ := List.mem_flatMap.mp member
  cases e with
  | base => exact .inl (List.mem_singleton.mp is ▸ inside)
  | settleFlush _ t nm => exact .inr ⟨t, nm, List.mem_singleton.mp is⟩
  | _ => cases is

variable {config : memory.Config} {deviceMtu : U32} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey}

theorem no_receive_event {es : List TcpSettleEv} {nm : Nat}
    (none_ : ∀ w ∈ es.flatMap (openResolutionFormWithSettle config deviceMtu key cookieKey).above,
      w ≠ .base (.call nm .receive) ∧ ∀ o, w ≠ .base (.opens o .receive))
    {x : Tagged Msg} (member : x ∈ subLog nm (toHostLog (project es))) {t : Nat} {d : Bytes} :
    x.ev ≠ .entry (.user t (.receive d)) := by
  intro is
  have asks : x.ev.above = [.receive] := by rw [is]; rfl
  obtain ⟨c, ofC, here⟩ := event_of_host (Uniq.mem_subLog member)
  rcases mem_project ofC with inside | ⟨_, _, rfl⟩
  · have taken {w : Above} (ask : w ∈ c.above) :=
      none_ (.base w) (List.mem_flatMap.mpr ⟨_, inside, List.mem_map_of_mem ask⟩)
    cases c with
    | host e =>
      obtain rfl := List.mem_singleton.mp here
      obtain ⟨pair, opens, ev⟩ := x
      obtain rfl : ev = _ := is
      cases opens with
      | none => exact (taken (w := .call nm .receive) List.mem_cons_self).1 rfl
      | some o => exact (taken (w := .opens o .receive) List.mem_cons_self).2 o rfl
    | abortOwe =>
      simp only [toHostLog, List.mem_cons, HostEv.conn.injEq, List.not_mem_nil, or_false] at here
      rcases here with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> cases is
    | release t nm' closes =>
      cases closes <;> simp only [toHostLog, List.mem_cons, HostEv.conn.injEq, List.not_mem_nil, or_false, ite_true,
        Bool.false_eq_true, ite_false, List.append_nil] at here
      · obtain ⟨-, rfl⟩ := here; cases is
      · rcases here with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> cases is
    | _ => first
      | exact nomatch asks.symm.trans (quiet_of_nothing_above rfl here)
      | exact nomatch here
  · exact nomatch asks.symm.trans (quiet_of_nothing_above rfl here)

theorem received_event {log es : List TcpSettleEv} {ds : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project log) ++ toHostLog (project es)) ds (tcpCookieTags cookieKey))
    (below : es.flatMap (openResolutionFormWithSettle config deviceMtu key cookieKey).below = [])
    {nm : Nat} (above : es.flatMap (openResolutionFormWithSettle config deviceMtu key cookieKey).above =
      [.base (.call nm .receive)])
    {who : Nat} {d : Bytes} (up : es.flatMap (openResolutionFormWithSettle config deviceMtu key cookieKey).up =
      [.base (.user who (.data d))]) :
    ∃ between x after t, subLog nm (toHostLog (project es)) = between ++ x :: after ∧
      Quiet (between.map Tagged.ev) ∧ x.ev = .entry (.user t (.receive d)) ∧
      ∀ y ∈ after, ∀ t' d', y.ev ≠ .entry (.user t' (.receive d')) := by
  have nothing {c : CallsEv Msg} (member : c ∈ project es) : c.below = [] := by
    rcases mem_project member with inside | ⟨_, _, rfl⟩
    · exact List.flatMap_eq_nil_iff.mp below _ inside
    · rfl
  -- No arrival among them, one rebuilt from a cookie included: the arrival that brought the cookie follows it.
  have arrival {i : Nat} {n : Nat} {x : Tagged Msg} (at_ : (toHostLog (project es))[i]? = some (.conn n x))
      {r : Rx} {m : RecvMore} : x.ev ≠ .entry (.received r m) := by
    intro is
    have member := List.mem_of_getElem? at_
    obtain ⟨c, inside, here⟩ := event_of_host member
    have named : n ∈ names (toHostLog (project log) ++ toHostLog (project es)) :=
      mem_names_of_conn_mem (List.mem_append_right _ member)
    obtain ⟨j, atJ⟩ := List.mem_iff_getElem?.mp (TcpLayerCookie.mem_subLog_of_conn_mem' (List.mem_append_right (toHostLog (project log)) member))
    obtain ⟨z, -, -, addressed, -⟩ := (reads.1 n named).2.2.2.2.2.2.2.1 j x atJ
    exact no_arrival_of_nothing_below (nothing inside) here (addressed (by rw [is]; rfl)) is
  have rebuilt {n : Nat} {x : Tagged Msg} (member : .conn n x ∈ toHostLog (project es)) {r : Rx} {m : RecvMore} :
      x.ev ≠ .rebuilt (.received r m) := by
    intro is
    obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp member
    obtain ⟨p, _, _, _, _, y, my, _, _, _, _, -, -, -, -, next, -⟩ :=
      reads.2.cookieOpensOk.1 ((toHostLog (project log)).length + i) n x r m
        (by rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact at_) is
    rw [Nat.add_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at next
    exact arrival next rfl
  obtain ⟨es₁, e, es₂, rfl, one, none_, rest⟩ := one_of_flatMap above
  have parts : toHostLog (project (es₁ ++ e :: es₂)) =
      toHostLog (project es₁) ++ (toHostLog e.toBase ++ toHostLog (project es₂)) := by
    rw [project_append, project_cons, toHostLog_append, toHostLog_append]
  have quiet : Quiet ((subLog nm (toHostLog (project es₁))).map Tagged.ev) := by
    have inside {x : Tagged Msg} (member : x ∈ subLog nm (toHostLog (project es₁))) :
        .conn nm x ∈ toHostLog (project (es₁ ++ e :: es₂)) := by
      rw [parts]; exact List.mem_append_left _ (Uniq.mem_subLog member)
    refine ⟨fun ev member => ?_, fun r m => ⟨fun member => ?_, fun member => ?_⟩⟩ <;>
      obtain ⟨x, inSub, is⟩ := List.mem_map.mp member
    · subst is
      obtain ⟨c, ofC, here⟩ := event_of_host (Uniq.mem_subLog inSub)
      refine quiet_of_nothing_above ?_ here
      rcases mem_project ofC with inside | ⟨_, _, rfl⟩
      · exact List.map_eq_nil_iff.mp (none_ _ inside)
      · rfl
    · obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp (inside inSub)
      exact arrival at_ is
    · exact rebuilt (inside inSub) is
  have told : ∀ u ∈ (openResolutionFormWithSettle config deviceMtu key cookieKey).up e,
      u = .base (.user who (.data d)) := fun u member =>
    List.mem_singleton.mp (up ▸ List.mem_flatMap.mpr ⟨e, by simp, member⟩)
  cases e with
  | base c =>
    have one : c.above = [.call nm .receive] := by
      have one : c.above.map TcpSettleAbove.base = [.call nm .receive].map TcpSettleAbove.base := one
      exact List.map_injective_iff.mpr (fun _ _ h => TcpSettleAbove.base.inj h) one
    have told : ∀ u ∈ c.up, u = .user who (.data d) := fun u member =>
      TcpSettleUp.base.inj (told _ (List.mem_map_of_mem member))
    cases c with
    | host e =>
      cases e with
      | conn nm' x =>
        obtain ⟨pair, opens, ev⟩ := x
        obtain ⟨ask, asks, is⟩ : ∃ ask, ev.above = [ask] ∧
            (match opens with | some o => Above.opens o ask | none => .call nm' ask) = .call nm .receive := by
          obtain ⟨ask, asks, is⟩ := List.map_eq_singleton_iff.mp one
          exact ⟨ask, asks, is⟩
        cases opens with
        | some => cases is
        | none =>
          cases is
          have told : ∀ u ∈ ev.up, u = .data d := fun u member =>
            (Up.user.inj (told _ (List.mem_append_right _ (List.mem_map_of_mem member)))).2
          have after : subLog nm (toHostLog (project (es₁ ++ .base (.host (.conn nm ⟨pair, none, ev⟩)) :: es₂))) =
              subLog nm (toHostLog (project es₁)) ++ ⟨pair, none, ev⟩ :: subLog nm (toHostLog (project es₂)) := by
            rw [parts, Uniq.subLog_append, Uniq.subLog_append]
            simp [TcpSettleEv.toBase, toHostLog, subLog]
          rw [after]
          cases ev with
          | entry en =>
            cases en with
            | user t c =>
              cases c <;> cases asks
              next d' =>
                obtain rfl := ToUser.data.inj (told _ List.mem_cons_self)
                exact ⟨_, _, _, t, rfl, quiet, rfl, fun _ later _ _ =>
                  no_receive_event (by rw [rest]; exact fun _ none_ => nomatch none_) later⟩
            | refused => cases told _ List.mem_cons_self
            | _ => cases asks
          | _ => cases asks
      | _ => cases one
    | hostRefused t ask why =>
      obtain rfl := List.singleton_inj.mp one
      cases told _ List.mem_cons_self
    | _ => cases one
  | _ => cases one

end TcpLayerReceiveGives
