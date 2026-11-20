import TcpEngineRefines.Trunk
import TcpEngineSpec.EnqueuePlain

/-! # `finish_effects` with no segment and nothing released

Stage 1 of the finalizer (Fable audit D4). When an event releases no
deferred segment and stages no segment, the translated `finish_effects`
decorates nothing: its piggyback scan finds no segment, the release loop
does not run, and its last loop moves each staged effect to its queue in
order (a notice to the application; the negative advice, a path discovery
and a path acknowledgment to IP), then clears the staged effects. That is
`TcpSpec.finishEffects_plain` followed by the fold of `TcpSpec.enqueue`
(`TcpSpec.enqueue_plain`).

`finish_effects_plain` states it for the engine: the TCB and every part of
the engine but the two queues and the staged effects are unchanged, and the
queues hold what they held, then the staged effects' items.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-- A staged effect that is not a segment. -/
def FxPlain (f : rules.Fx B) : Prop := ∀ p, f ≠ .Segment p

/-- What the last loop of `finish_effects` gives IP for a staged effect. -/
def fxIp : rules.Fx B → List (types.IpOutput B)
  | .NegativeAdvice => [.NegativeAdvice]
  | .PathDiscovery => [.DiscoverPath]
  | .PathAck a => [.PathAck a]
  | _ => []

/-- What the last loop of `finish_effects` gives the application. -/
def fxUser : rules.Fx B → List (types.Notice B)
  | .Notice n => [n]
  | _ => []

/-- The IP items are `enqueue`'s for the effect's view. -/
theorem fxIp_view (view : B → Slice U8) (pair : TcpSpec.SocketPair) (f : rules.Fx B) :
    (fxIp f).map (ipOutput view pair) = TcpSpec.plainIp pair (effect view f) := by
  cases f with
  | Notice n => cases n <;> rfl
  | _ => rfl

/-- The application items are `enqueue`'s for the effect's view. -/
theorem fxUser_view (view : B → Slice U8) (f : rules.Fx B) (plain : FxPlain f) :
    (fxUser f).map (notice view) = TcpSpec.plainUser (effect view f) := by
  cases f with
  | Segment p => exact absurd rfl (plain p)
  | Notice n => cases n <;> rfl
  | _ => rfl

theorem flatMap_ip_view (view : B → Slice U8) (pair : TcpSpec.SocketPair) (l : List (rules.Fx B)) :
    (l.flatMap fxIp).map (ipOutput view pair) =
      (l.map (effect view)).flatMap (TcpSpec.plainIp pair) := by
  induction l with
  | nil => rfl
  | cons f l ih => simp only [List.flatMap_cons, List.map_append, ih, fxIp_view, List.map_cons]

theorem flatMap_user_view (view : B → Slice U8) (l : List (rules.Fx B)) (plain : ∀ f ∈ l, FxPlain f) :
    (l.flatMap fxUser).map (notice view) = (l.map (effect view)).flatMap TcpSpec.plainUser := by
  induction l with
  | nil => rfl
  | cons f l ih =>
    simp only [List.flatMap_cons, List.map_append, List.map_cons,
      ih (fun g hg => plain g (List.mem_cons_of_mem f hg)),
      fxUser_view view f (plain f List.mem_cons_self)]

/-- The staged items of a view with no segment are plain. -/
theorem plain_of_effects (view : B → Slice U8) (l : List (rules.Fx B))
    (h : TcpSpec.Plain (l.map (effect view))) : ∀ f ∈ l, FxPlain f := by
  intro f hf p hp
  subst hp
  exact h _ (List.mem_map_of_mem hf) _ rfl

/-! ## The three loops -/

/-- The piggyback scan over staged effects with no segment finds none. -/
theorem finish_effects_loop0_plain (W : World B S) (t : control.Tcb) (i : U64)
    (sr : send.SentRing SENT) (r : send.Ranges B SLOTS) (w : receive.Window RECV RECV_WORDS)
    (sb : send.Scoreboard SACK_WORDS) (q : queue.Queue (types.IpOutput B) IPQ)
    (q1 : queue.Queue (types.Notice B) USERQ) (a : Array (Option (rules.Fx B)) 24#usize)
    (i1 : Usize) (a1 : Array (Option (types.Segment B)) DEFER) (i2 i3 : Usize)
    (o : Option (types.Segment B)) (t1 : S) (c : control.Choice) (i4 : Usize) (b b1 : Bool)
    (le : i1.val ≤ 24) (plain : ∀ k p, k < i1.val → a.val[k]? ≠ some (some (.Segment p))) :
    ∀ (d : Nat) (pg : Bool) (i5 : Usize), i1.val - i5.val = d →
      rules.TcpConnection.finish_effects_loop0 W.asRef W.asMut W.clone W.services t i sr r w sb q q1 a i1
        a1 i2 i3 o t1 c i4 b b1 pg i5 = ok pg := by
  intro d
  induction d with
  | zero =>
    intro pg i5 hd
    unfold rules.TcpConnection.finish_effects_loop0
    have : ¬ i5 < i1 := by intro h; have : i5.val < i1.val := h; omega
    simp only [this, ↓reduceIte]
  | succ d ih =>
    intro pg i5 hd
    unfold rules.TcpConnection.finish_effects_loop0
    have hlt : i5 < i1 := by show i5.val < i1.val; omega
    have len : a.val.length = 24 := by simp [a.property]
    obtain ⟨x, hx, hxv⟩ := TableProofs.ok_of_spec
      (Array.index_usize_spec a i5 (by show i5.val < a.val.length; rw [len]; omega))
    obtain ⟨i6, hi6, hi6v⟩ := TableProofs.ok_of_spec (Usize.add_spec (x := i5) (y := 1#usize)
      (by scalar_tac))
    have carry : rules.TcpConnection.carries_more W.asRef W.asMut W.clone W.services
        { tcb := t, unsent := i, sent := sr, ranges := r, window := w, peer := sb, ip := q,
          user := q1, fx := a, fx_len := i1, deferred := a1, deferred_len := i2, releasing := i3,
          retained_syn := o, services := t1, choice := c, batch_reserve := i4, owed := b,
          spent_cached := b1 } i5 =
        ok false := by
      unfold rules.TcpConnection.carries_more
      simp only [hx, bind_ok]
      have hk := plain i5.val
      have hget : a.val[i5.val]? = some x := by
        rw [hxv]; simp [List.getElem?_eq_getElem (show i5.val < a.val.length by rw [len]; omega)]
      cases x with
      | none => rfl
      | some f =>
        cases f with
        | Segment p => exact absurd hget (hk p (by omega))
        | _ => rfl
    simp only [hlt, ↓reduceIte, carry, bind_ok, hi6, Bool.or_false]
    exact ih pg i6 (by rw [hi6v]; simp; omega)

/-- With nothing released the release loop does not run. -/
theorem finish_effects_loop1_quiet (W : World B S)
    (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (b : rules.Before)
    (quiet : s.releasing.val = 0) :
    rules.TcpConnection.finish_effects_loop1 W.asRef W.asMut W.clone W.services s b false 0#usize =
      ok (s.tcb, s.unsent, s.sent, s.ranges, s.window, s.peer, s.ip, s.user, s.fx, s.fx_len,
        s.deferred, s.deferred_len, s.releasing, s.retained_syn, s.services, s.choice,
        s.batch_reserve, s.owed, s.spent_cached, false) := by
  unfold rules.TcpConnection.finish_effects_loop1
  have : ¬ (0#usize : Usize) < s.releasing := by
    intro h; have : (0#usize : Usize).val < s.releasing.val := h; simp at this; omega
  simp only [this, ↓reduceIte]

theorem drop_succ_take {α : Type} (l : List α) (j n : Nat) (x : α) (rest : List α)
    (h : (l.drop j).take (n + 1) = x :: rest) : l[j]? = some x ∧ (l.drop (j + 1)).take n = rest := by
  have hl : j < l.length := by
    by_contra hc
    rw [List.drop_eq_nil_of_le (by omega)] at h
    simp at h
  rw [List.drop_eq_getElem_cons hl, List.take_succ_cons] at h
  simp only [List.cons.injEq] at h
  exact ⟨by rw [List.getElem?_eq_getElem hl, h.1], h.2⟩

/-- The last loop over staged effects with no segment: each goes to its queue. -/
theorem finish_effects_loop2_plain (W : World B S) (b : rules.Before) (acked : Bool) :
    ∀ (d : Nat) (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (j : Usize)
      (rest : List (rules.Fx B)) (xs : List (types.IpOutput B)) (ys : List (types.Notice B)),
      s.fx_len.val - j.val = d → j.val ≤ s.fx_len.val → s.fx_len.val ≤ 24 →
      (s.fx.val.drop j.val).take (s.fx_len.val - j.val) = rest.map some →
      (∀ f ∈ rest, FxPlain f) →
      QueueProofs.Holds s.ip xs → QueueProofs.Holds s.user ys →
      xs.length + (rest.flatMap fxIp).length ≤ IPQ.val →
      ys.length + (rest.flatMap fxUser).length ≤ USERQ.val →
      ∃ ip' user' fx', (∀ pg, rules.TcpConnection.finish_effects_loop2 W.asRef W.asMut W.clone W.services s b
          pg acked j =
          ok (s.tcb, s.unsent, s.sent, s.ranges, s.window, s.peer, ip', user', fx', s.deferred,
            s.deferred_len, s.releasing, s.retained_syn, s.services, s.choice, s.batch_reserve,
            s.owed, s.spent_cached, acked)) ∧
        QueueProofs.Holds ip' (xs ++ rest.flatMap fxIp) ∧
        QueueProofs.Holds user' (ys ++ rest.flatMap fxUser) := by
  intro d
  induction d with
  | zero =>
    intro s j rest xs ys hd hj hl items _ hip huser _ _
    have hn : s.fx_len.val - j.val = 0 := hd
    rw [hn, List.take_zero] at items
    have : rest = [] := List.map_eq_nil_iff.mp items.symm
    subst this
    refine ⟨s.ip, s.user, s.fx, fun pg => ?_, by simpa using hip, by simpa using huser⟩
    unfold rules.TcpConnection.finish_effects_loop2
    have : ¬ j < s.fx_len := by intro h; have : j.val < s.fx_len.val := h; omega
    simp only [this, ↓reduceIte]
  | succ d ih =>
    intro s j rest xs ys hd hj hl items plain hip huser rip ruser
    have hlt : j < s.fx_len := by show j.val < s.fx_len.val; omega
    have len : s.fx.val.length = 24 := by simp [s.fx.property]
    rw [show s.fx_len.val - j.val = d + 1 by omega] at items
    obtain ⟨f, rest', hrest⟩ : ∃ f rest', rest = f :: rest' := by
      cases rest with
      | nil => exfalso; simp at items; omega
      | cons f rest' => exact ⟨f, rest', rfl⟩
    subst hrest
    obtain ⟨hget, items'⟩ := drop_succ_take s.fx.val j.val d (some f) (rest'.map some) items
    have pf := plain f List.mem_cons_self
    have plain' : ∀ g ∈ rest', FxPlain g := fun g hg => plain g (List.mem_cons_of_mem f hg)
    obtain ⟨⟨o, back⟩, hm, ho, hb⟩ := TableProofs.ok_of_spec
      (Array.index_mut_usize_spec s.fx j (by show j.val < s.fx.val.length; rw [len]; omega))
    have hof : o = some f := by
      rw [ho]
      have h' := hget
      rw [List.getElem?_eq_getElem (show j.val < s.fx.val.length by rw [len]; omega)] at h'
      exact Option.some.inj h'
    obtain ⟨j1, hj1, hj1v⟩ := TableProofs.ok_of_spec (Usize.add_spec (x := j) (y := 1#usize)
      (by scalar_tac))
    have j1v : j1.val = j.val + 1 := by rw [hj1v]; rfl
    -- After the push the staged items from `j + 1` are unchanged.
    have keep : ∀ (s1 : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER),
        s1.fx = back none → s1.fx_len = s.fx_len →
        (s1.fx.val.drop j1.val).take (s1.fx_len.val - j1.val) = rest'.map some := by
      intro s1 h1 h2
      rw [h1, h2, hb, Array.set_val_eq, j1v, List.drop_set_of_lt (show j.val < j.val + 1 by omega)]
      rw [show s.fx_len.val - (j.val + 1) = d by omega]
      exact items'
    cases f with
    | Segment p => exact absurd rfl (pf p)
    | Notice n =>
      have room : ys.length < USERQ.val := by simp [fxUser] at ruser; omega
      obtain ⟨res, q', hpush, hq⟩ := QueueProofs.push_spec s.user ys huser n
      rcases hq with ⟨-, -, hq⟩ | ⟨full, -, -⟩
      · obtain ⟨ip', user', fx', hl', hip', huser'⟩ :=
          ih { s with user := q', fx := back none } j1 rest' xs (ys ++ [n])
            (by simp only; rw [j1v]; omega) (by simp only; rw [j1v]; omega) hl
            (keep _ rfl rfl) plain' hip hq (by simpa [fxIp] using rip)
            (by simp [fxUser] at ruser ⊢; omega)
        refine ⟨ip', user', fx', fun pg => ?_, by simpa [fxIp] using hip',
          by simpa [fxUser] using huser'⟩
        unfold rules.TcpConnection.finish_effects_loop2
        simp only [hlt, ↓reduceIte, hm, bind_ok, hof, core.option.Option.take]
        show (do
            let (self1, acked1) ← (do
              let (_, q) ← fictionet_core.queue.Queue.push s.user n
              ok ({ s with user := q, fx := back none }, acked))
            let j1 ← j + 1#usize
            rules.TcpConnection.finish_effects_loop2 W.asRef W.asMut W.clone W.services self1 b pg acked1 j1) = _
        simp only [hpush, bind_tc_ok, hj1]
        exact hl' pg
      · omega
    | NegativeAdvice =>
      have room : xs.length < IPQ.val := by simp [fxIp] at rip; omega
      obtain ⟨res, q', hpush, hq⟩ := QueueProofs.push_spec s.ip xs hip types.IpOutput.NegativeAdvice
      rcases hq with ⟨-, -, hq⟩ | ⟨full, -, -⟩
      · obtain ⟨ip', user', fx', hl', hip', huser'⟩ :=
          ih { s with ip := q', fx := back none } j1 rest' (xs ++ [.NegativeAdvice]) ys
            (by simp only; rw [j1v]; omega) (by simp only; rw [j1v]; omega) hl
            (keep _ rfl rfl) plain' hq huser (by simp [fxIp] at rip ⊢; omega)
            (by simpa [fxUser] using ruser)
        refine ⟨ip', user', fx', fun pg => ?_, by simpa [fxIp] using hip',
          by simpa [fxUser] using huser'⟩
        unfold rules.TcpConnection.finish_effects_loop2
        simp only [hlt, ↓reduceIte, hm, bind_ok, hof, core.option.Option.take]
        show (do
            let (self1, acked1) ← (do
              let (_, q) ← fictionet_core.queue.Queue.push s.ip types.IpOutput.NegativeAdvice
              ok ({ s with ip := q, fx := back none }, acked))
            let j1 ← j + 1#usize
            rules.TcpConnection.finish_effects_loop2 W.asRef W.asMut W.clone W.services self1 b pg acked1 j1) = _
        simp only [hpush, bind_tc_ok, hj1]
        exact hl' pg
      · omega
    | PathDiscovery =>
      have room : xs.length < IPQ.val := by simp [fxIp] at rip; omega
      obtain ⟨res, q', hpush, hq⟩ := QueueProofs.push_spec s.ip xs hip types.IpOutput.DiscoverPath
      rcases hq with ⟨-, -, hq⟩ | ⟨full, -, -⟩
      · obtain ⟨ip', user', fx', hl', hip', huser'⟩ :=
          ih { s with ip := q', fx := back none } j1 rest' (xs ++ [.DiscoverPath]) ys
            (by simp only; rw [j1v]; omega) (by simp only; rw [j1v]; omega) hl
            (keep _ rfl rfl) plain' hq huser (by simp [fxIp] at rip ⊢; omega)
            (by simpa [fxUser] using ruser)
        refine ⟨ip', user', fx', fun pg => ?_, by simpa [fxIp] using hip',
          by simpa [fxUser] using huser'⟩
        unfold rules.TcpConnection.finish_effects_loop2
        simp only [hlt, ↓reduceIte, hm, bind_ok, hof, core.option.Option.take]
        show (do
            let (self1, acked1) ← (do
              let (_, q) ← fictionet_core.queue.Queue.push s.ip types.IpOutput.DiscoverPath
              ok ({ s with ip := q, fx := back none }, acked))
            let j1 ← j + 1#usize
            rules.TcpConnection.finish_effects_loop2 W.asRef W.asMut W.clone W.services self1 b pg acked1 j1) = _
        simp only [hpush, bind_tc_ok, hj1]
        exact hl' pg
      · omega
    | PathAck ack =>
      have room : xs.length < IPQ.val := by simp [fxIp] at rip; omega
      obtain ⟨res, q', hpush, hq⟩ := QueueProofs.push_spec s.ip xs hip (types.IpOutput.PathAck ack)
      rcases hq with ⟨-, -, hq⟩ | ⟨full, -, -⟩
      · obtain ⟨ip', user', fx', hl', hip', huser'⟩ :=
          ih { s with ip := q', fx := back none } j1 rest' (xs ++ [.PathAck ack]) ys
            (by simp only; rw [j1v]; omega) (by simp only; rw [j1v]; omega) hl
            (keep _ rfl rfl) plain' hq huser (by simp [fxIp] at rip ⊢; omega)
            (by simpa [fxUser] using ruser)
        refine ⟨ip', user', fx', fun pg => ?_, by simpa [fxIp] using hip',
          by simpa [fxUser] using huser'⟩
        unfold rules.TcpConnection.finish_effects_loop2
        simp only [hlt, ↓reduceIte, hm, bind_ok, hof, core.option.Option.take]
        show (do
            let (self1, acked1) ← (do
              let (_, q) ← fictionet_core.queue.Queue.push s.ip (types.IpOutput.PathAck ack)
              ok ({ s with ip := q, fx := back none }, acked))
            let j1 ← j + 1#usize
            rules.TcpConnection.finish_effects_loop2 W.asRef W.asMut W.clone W.services self1 b pg acked1 j1) = _
        simp only [hpush, bind_tc_ok, hj1]
        exact hl' pg
      · omega

/-- The staged places hold their items, each present. -/
theorem take_of_full {α : Type} :
    ∀ (l : List (Option α)), (∀ o ∈ l, o.isSome) → l = (l.filterMap id).map some
  | [], _ => rfl
  | none :: _, h => by simp at h
  | some x :: l, h => by
    show some x :: l = some x :: (l.filterMap id).map some
    exact congrArg _ (take_of_full l (fun o ho => h o (List.mem_cons_of_mem _ ho)))

/-- `finish_effects` with nothing released and no segment staged: the
staged effects go to their queues in order, and nothing else changes. -/
theorem finish_effects_plain (W : World B S)
    (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (b : rules.Before)
    (xs : List (types.IpOutput B)) (ys : List (types.Notice B))
    (quiet : s.releasing.val = 0) (le : s.fx_len.val ≤ 24)
    (full : ∀ o ∈ s.fx.val.take s.fx_len.val, o.isSome)
    (plain : ∀ f ∈ taken s.fx s.fx_len, FxPlain f)
    (hip : QueueProofs.Holds s.ip xs) (huser : QueueProofs.Holds s.user ys)
    (rip : xs.length + ((taken s.fx s.fx_len).flatMap fxIp).length ≤ IPQ.val)
    (ruser : ys.length + ((taken s.fx s.fx_len).flatMap fxUser).length ≤ USERQ.val) :
    ∃ ip' user' fx', rules.TcpConnection.finish_effects W.asRef W.asMut W.clone W.services s b =
        ok (false, { s with ip := ip', user := user', fx := fx', fx_len := 0#usize }) ∧
      QueueProofs.Holds ip' (xs ++ (taken s.fx s.fx_len).flatMap fxIp) ∧
      QueueProofs.Holds user' (ys ++ (taken s.fx s.fx_len).flatMap fxUser) := by
  have items : (s.fx.val.drop (0#usize : Usize).val).take (s.fx_len.val - (0#usize : Usize).val) =
      (taken s.fx s.fx_len).map some := by
    have z : (0#usize : Usize).val = 0 := rfl
    rw [z, List.drop_zero, Nat.sub_zero]
    unfold taken
    exact take_of_full _ full
  have noSeg : ∀ k p, k < s.fx_len.val → s.fx.val[k]? ≠ some (some (.Segment p)) := by
    intro k p hk h
    have hk' : k < (s.fx.val.take s.fx_len.val).length := by
      simp [s.fx.property]; omega
    have hin : some (rules.Fx.Segment p) ∈ s.fx.val.take s.fx_len.val := by
      rw [List.mem_iff_getElem?]
      exact ⟨k, by rw [List.getElem?_take]; simp [hk, h]⟩
    have : rules.Fx.Segment p ∈ taken s.fx s.fx_len := by
      unfold taken
      exact List.mem_filterMap.mpr ⟨_, hin, rfl⟩
    exact plain _ this p rfl
  have h0 := finish_effects_loop0_plain W s.tcb s.unsent s.sent s.ranges s.window s.peer s.ip
    s.user s.fx s.fx_len s.deferred s.deferred_len s.releasing s.retained_syn s.services
    s.choice s.batch_reserve s.owed s.spent_cached le noSeg s.fx_len.val
  obtain ⟨ip', user', fx', h2, hip', huser'⟩ := finish_effects_loop2_plain W b false _ s 0#usize (taken s.fx s.fx_len) xs ys rfl
    (by simp) le items plain hip huser rip ruser
  refine ⟨ip', user', fx', ?_, hip', huser'⟩
  unfold rules.TcpConnection.finish_effects
  have q0 : ¬ s.releasing > 0#usize := by
    intro h; have : (0#usize : Usize).val < s.releasing.val := h; simp at this; omega
  rw [h0 _ 0#usize (by simp), bind_ok, finish_effects_loop1_quiet W s b quiet, bind_ok]
  simp only [uncurry, q0, ↓reduceIte, bind_ok, h2]

#print axioms finish_effects_loop2_plain
#print axioms finish_effects_plain

end TcpEngineRefines
