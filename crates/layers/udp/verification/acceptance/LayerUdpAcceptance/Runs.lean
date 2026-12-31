import UdpLayer.Inv.Sim

/-! # RFC acceptance of the UDP layer: short runs of `rfc/udp`

Inversions of a run of `Udp.Host.form` and of the sub-logs a call or an
arrival makes, which the `udp_meets_rfc` mutant run reads
(`LayerUdpAcceptance.lean`). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc

namespace UdpLayerAcceptance

theorem forall₂_singleton_left {α β : Type} {R : α → β → Prop} {a : α} {bs : List β}
    (h : List.Forall₂ R [a] bs) : ∃ b, bs = [b] ∧ R a b := by
  cases h with
  | cons hab hnil => cases hnil; exact ⟨_, rfl, hab⟩

theorem forall₂_nil_left {α β : Type} {R : α → β → Prop} {bs : List β}
    (h : List.Forall₂ R [] bs) : bs = [] := by
  cases h; rfl

theorem runs_nil_inv {Q E : Type} {init : Q → Prop} {step : Q → E → Q → Prop} {q : Q}
    (h : Machines.Rfc.Runs init step [] q) : init q := by
  generalize hl : ([] : List E) = xs at h
  cases h with
  | nil hi => exact hi
  | snoc _ _ => simp at hl

theorem runs_snoc_inv {Q E : Type} {init : Q → Prop} {step : Q → E → Q → Prop}
    {l : List E} {e : E} {q' : Q}
    (h : Machines.Rfc.Runs init step (l ++ [e]) q') :
    ∃ q, Machines.Rfc.Runs init step l q ∧ step q e q' := by
  generalize hl : l ++ [e] = xs at h
  cases h with
  | nil _ => simp at hl
  | snoc hr hs =>
    rename_i log' q0 e'
    have hlen : l.length = log'.length := by
      have := congrArg List.length hl
      simp at this
      exact this
    obtain ⟨rfl, h2⟩ := List.append_inj hl hlen
    simp only [List.cons.injEq, and_true] at h2
    subst h2
    exact ⟨q0, hr, hs⟩

/-- The states of a three-event run: the first one `init` allows, then a step
for each event. -/
structure RunsTripleOut {Q E : Type} (init : Q → Prop) (step : Q → E → Q → Prop)
    (e1 e2 e3 : E) (q0 q1 q2 q3 : Q) : Prop where
  /-- `init` allows the first state. -/
  starts : init q0
  /-- The first event steps from it. -/
  first : step q0 e1 q1
  /-- The second event steps on. -/
  second : step q1 e2 q2
  /-- The third event steps to the last state. -/
  third : step q2 e3 q3

theorem runs_triple {Q E : Type} {init : Q → Prop} {step : Q → E → Q → Prop}
    {e1 e2 e3 : E} {q3 : Q}
    (h : Machines.Rfc.Runs init step (([e1] ++ [e2]) ++ [e3]) q3) :
    ∃ q0 q1 q2, RunsTripleOut init step e1 e2 e3 q0 q1 q2 q3 := by
  obtain ⟨q2, h2, s3⟩ := runs_snoc_inv h
  obtain ⟨q1, h1, s2⟩ := runs_snoc_inv h2
  have h1' : Machines.Rfc.Runs init step ([] ++ [e1]) q1 := h1
  obtain ⟨q0, h0, s1⟩ := runs_snoc_inv h1'
  exact ⟨q0, q1, q2, { starts := runs_nil_inv h0, first := s1, second := s2, third := s3 }⟩

/-- Every `Udp.Host.Ev` carries at least one visible item on one of its four
sides. -/
theorem ev_side_nonempty {M : Type} (e : Udp.Host.Ev M) :
    e.below ≠ [] ∨ e.above ≠ [] ∨ e.up ≠ [] ∨ e.down ≠ [] := by
  cases e with
  | step ev r =>
    cases ev <;> simp [Udp.Host.Ev.below, Udp.Host.Ev.above, Udp.Host.Ev.up, Udp.Host.Ev.down]
  | bound | take => simp [Udp.Host.Ev.above]
  | send _ _ _ _ => simp [Udp.Host.Ev.down]
  | failSend _ _ _ _ => simp [Udp.Host.Ev.up]
  | failEnded _ _ _ _ => simp [Udp.Host.Ev.up]
  | takeError _ => simp [Udp.Host.Ev.below]
  | deliverError _ => simp [Udp.Host.Ev.up]
  | upperRefusal => simp [Udp.Host.Ev.above]

/-- A sub-log of the one event `e`, which takes the call `w` from above, hands
`u` up, and nothing else. -/
structure SingleAboveUpOut {M : Type} (es : List (Udp.Host.Ev M)) (w : Udp.Host.Call)
    (u : Udp.Host.Up M) (e : Udp.Host.Ev M) : Prop where
  /-- The sub-log is `e` alone. -/
  one : es = [e]
  /-- It takes nothing from below. -/
  below : e.below = []
  /-- It takes `w` from above. -/
  above : e.above = [w]
  /-- It hands `u` up. -/
  up : e.up = [u]
  /-- It hands nothing down. -/
  down : e.down = []

/-- A sub-log whose only visible items are one `above` call `w` (which always
produces a non-empty `up`) and one `up` item `u` consists of a single event. -/
theorem single_above_up {M : Type} {es : List (Udp.Host.Ev M)} {w : Udp.Host.Call}
    {u : Udp.Host.Up M}
    (hb : es.flatMap Udp.Host.Ev.below = [])
    (ha : es.flatMap Udp.Host.Ev.above = [w])
    (hu : es.flatMap Udp.Host.Ev.up = [u])
    (hd : es.flatMap Udp.Host.Ev.down = [])
    (hw : ∀ e : Udp.Host.Ev M, e.above = [w] → e.up ≠ []) :
    ∃ e, SingleAboveUpOut es w u e := by
  induction es with
  | nil => simp at ha
  | cons e rest ih =>
    simp only [List.flatMap_cons, List.append_eq_nil_iff] at hb hd
    simp only [List.flatMap_cons] at ha hu
    cases hea : e.above with
    | nil =>
      rw [hea, List.nil_append] at ha
      cases heu : e.up with
      | nil =>
        rcases ev_side_nonempty e with h | h | h | h
        · exact absurd hb.1 h
        · exact absurd hea h
        · exact absurd heu h
        · exact absurd hd.1 h
      | cons u1 us1 =>
        rw [heu, List.cons_append, List.cons.injEq] at hu
        obtain ⟨-, hus⟩ := hu
        rw [List.append_eq_nil_iff] at hus
        have hmem : ∃ e' ∈ rest, e'.above = [w] := by
          have : w ∈ rest.flatMap Udp.Host.Ev.above := by rw [ha]; simp
          obtain ⟨e', he', hwe'⟩ := List.mem_flatMap.1 this
          have hsub : e'.above = [w] := by
            cases h1 : e'.above with
            | nil => simp [h1] at hwe'
            | cons a ws =>
              have hlen : (rest.flatMap Udp.Host.Ev.above).length = 1 := by rw [ha]; rfl
              have hle : e'.above.length ≤ (rest.flatMap Udp.Host.Ev.above).length := by
                clear this ih ha hb hd hus hwe' h1 hlen
                induction rest with
                | nil => cases he'
                | cons x xs ixs =>
                  simp only [List.flatMap_cons, List.length_append]
                  rcases List.mem_cons.1 he' with rfl | hmem'
                  · omega
                  · have := ixs hmem'; omega
              rw [h1] at hwe' hle
              cases ws with
              | nil => simp at hwe'; subst hwe'; rfl
              | cons _ _ =>
                simp only [List.length_cons] at hle
                omega
          exact ⟨e', he', hsub⟩
        obtain ⟨e', he', hwe'⟩ := hmem
        have heu' : e'.up = [] := List.flatMap_eq_nil_iff.1 hus.2 e' he'
        exact absurd heu' (hw e' hwe')
    | cons w1 ws1 =>
      rw [hea, List.cons_append, List.cons.injEq] at ha
      obtain ⟨rfl, hws⟩ := ha
      rw [List.append_eq_nil_iff] at hws
      have hea1 : e.above = [w1] := by rw [hea, hws.1]
      have hne := hw e hea1
      cases heu : e.up with
      | nil => exact absurd heu hne
      | cons u1 us1 =>
        rw [heu, List.cons_append, List.cons.injEq] at hu
        obtain ⟨rfl, hus⟩ := hu
        rw [List.append_eq_nil_iff] at hus
        cases rest with
        | nil =>
          exact ⟨e,
            { one := rfl, below := hb.1, above := hea1, up := (by rw [heu, hus.1]),
              down := hd.1 }⟩
        | cons e2 rest2 =>
          simp only [List.flatMap_cons, List.append_eq_nil_iff] at hb hd hws hus
          rcases ev_side_nonempty e2 with h | h | h | h
          · exact absurd hb.2.1 h
          · exact absurd hws.2.1 h
          · exact absurd hus.2.1 h
          · exact absurd hd.2.1 h

/-- A sub-log of the one event `e`, which takes `b` from below and nothing
else. -/
structure SingleBelowOut {M : Type} (es : List (Udp.Host.Ev M)) (b : Udp.Host.FromIp M)
    (e : Udp.Host.Ev M) : Prop where
  /-- The sub-log is `e` alone. -/
  one : es = [e]
  /-- It takes `b` from below. -/
  below : e.below = [b]
  /-- It takes nothing from above. -/
  above : e.above = []
  /-- It hands nothing up. -/
  up : e.up = []
  /-- It hands nothing down. -/
  down : e.down = []

/-- A sub-log whose only visible item is one `below` input `b` consists of a
single event. -/
theorem single_below {M : Type} {es : List (Udp.Host.Ev M)} {b : Udp.Host.FromIp M}
    (hb : es.flatMap Udp.Host.Ev.below = [b])
    (ha : es.flatMap Udp.Host.Ev.above = [])
    (hu : es.flatMap Udp.Host.Ev.up = [])
    (hd : es.flatMap Udp.Host.Ev.down = []) :
    ∃ e, SingleBelowOut es b e := by
  cases es with
  | nil => simp at hb
  | cons e rest =>
    simp only [List.flatMap_cons, List.append_eq_nil_iff] at ha hu hd
    simp only [List.flatMap_cons] at hb
    cases heb : e.below with
    | nil =>
      rcases ev_side_nonempty e with h | h | h | h
      · exact absurd heb h
      · exact absurd ha.1 h
      · exact absurd hu.1 h
      · exact absurd hd.1 h
    | cons b1 bs1 =>
      rw [heb, List.cons_append, List.cons.injEq] at hb
      obtain ⟨rfl, hbs⟩ := hb
      rw [List.append_eq_nil_iff] at hbs
      cases rest with
      | nil =>
        exact ⟨e,
          { one := rfl, below := (by rw [heb, hbs.1]), above := ha.1, up := hu.1,
            down := hd.1 }⟩
      | cons e2 rest2 =>
        simp only [List.flatMap_cons, List.append_eq_nil_iff] at ha hu hd hbs
        rcases ev_side_nonempty e2 with h | h | h | h
        · exact absurd hbs.2.1 h
        · exact absurd ha.2.1 h
        · exact absurd hu.2.1 h
        · exact absurd hd.2.1 h

end UdpLayerAcceptance
