import LinkLayer.Top.Form.Rule
import IpLayer.Top.Runs.OwnClock
import StackProofs.Acceptance.ControlArrivals

/-! # Quiet Link and IP event predicates and prefix-tail preservation

Leaf predicates for Link and IP log events that carry no direct setting,
station, neighbour, or configuration commit event, together with generic
suffix-preservation helpers used to lift layer relations without touching
initial-state witnesses. -/

open IpLayerTop LinkLayerForm

set_option autoImplicit false

namespace StackGlue.Poll

/-- An IP log event is neither a setting change nor a configuration commit. -/
@[simp] def IpEvSetsNothing (e : IpNativeRoutedEv) : Prop :=
  (∀ ev, e ≠ .evolved (.setting ev)) ∧ ∀ c, e ≠ .evolved (.commit c)

/-- It sets nothing and is no datagram refused inside the host, so IP's clock is at its time. A datagram crosses inside the host
only where `apart` holds. -/
def IpEvQuiet (apart : Prop) (e : IpNativeRoutedEv) : Prop :=
  IpEvSetsNothing e ∧ e.refusedInside = false ∧ (StackAccept.insideOnly e = true → apart)

theorem IpEvQuiet.mono {apart apart' : Prop} {e : IpNativeRoutedEv} (quiet : IpEvQuiet apart e) (still : apart → apart') : IpEvQuiet
    apart' e :=
  ⟨quiet.1, quiet.2.1, still ∘ quiet.2.2⟩

/-- A Link log event is not a setter's request for an anycast address. -/
def SetsNoAnycast (e : LinkConfigEv) : Prop :=
  ∀ time address preferred valid own reports,
    e ≠ .directRequest6 time (.install address true preferred valid) own reports

/-- A Link log event is no station address change, no taught neighbour and no request for an anycast address. -/
def LinkEvQuiet (e : LinkConfigEv) : Prop :=
  (∀ a, e ≠ .directSetAddress a) ∧ (∀ a m clk, e ≠ .directLearn4 a m clk) ∧ SetsNoAnycast e

/-- A Link log event is a normal rule event, carrying no direct address,
broadcast, station, or neighbour operation. -/
def LinkEvNormal (e : LinkConfigEv) : Prop :=
  ∃ ev, e = .normal ev

theorem LinkEvNormal.quiet {e : LinkConfigEv} (h : LinkEvNormal e) : LinkEvQuiet e := by
  obtain ⟨_, rfl⟩ := h
  exact ⟨nofun, nofun, nofun⟩

theorem linkEvNormal_of_normal (ev : _root_.Link.Calls.Ev) : LinkEvNormal (.normal ev) :=
  ⟨ev, rfl⟩

theorem linkEvNormal_map_normal (es : List _root_.Link.Calls.Ev) :
    ∀ e ∈ es.map LinkConfigEv.normal, LinkEvNormal e := by
  intro e he
  obtain ⟨ev, _, rfl⟩ := List.mem_map.mp he
  exact ⟨ev, rfl⟩

theorem ipEvQuiet_of_normal {apart : Prop} (ev : FictionetSpec.Ip.Host.Whole.Ev) :
    IpEvQuiet apart (.evolved (.normal ev)) :=
  ⟨⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩, rfl, nofun⟩

theorem ipEvQuiet_of_configuredReconfig6 {apart : Prop} (ev : FictionetSpec.Ip.Host.Whole.Ev)
    (e6 : IpLayerHost.Addresses6) (gw6 : Aeneas.Std.U128) (t : Aeneas.Std.U64)
    (six' : FictionetSpec.Ip.Host.Whole.Six) :
    IpEvQuiet apart (.evolved (.configuredReconfig6 ev e6 gw6 t six')) :=
  ⟨⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩, rfl, nofun⟩

/-- Every event in `l` after the prefix `l₀` satisfies `P`. -/
def EventTailFrom {E : Type} (P : E → Prop) (l₀ l : List E) : Prop :=
  l₀ <+: l → ∀ e ∈ l.drop l₀.length, P e

theorem EventTailFrom.nil_log {E : Type} {P : E → Prop} {l₀ : List E} : EventTailFrom P l₀ [] := by
  intro hpre e he
  obtain ⟨t, ht⟩ := hpre
  cases l₀ with
  | nil => simp at he
  | cons _ _ => cases ht

theorem EventTailFrom.refl {E : Type} {P : E → Prop} {l₀ : List E} : EventTailFrom P l₀ l₀ := by
  intro _ e he
  simp at he

theorem EventTailFrom.append {E : Type} {P : E → Prop} {l₀ l es : List E}
    (hprev : EventTailFrom P l₀ l) (hes : ∀ e ∈ es, P e) : EventTailFrom P l₀ (l ++ es) := by
  intro hpre e he
  by_cases hle : l₀.length ≤ l.length
  · have hpre_l : l₀ <+: l := by
      obtain ⟨t, ht⟩ := hpre
      refine ⟨l.drop l₀.length, ?_⟩
      have htake := congrArg (List.take l₀.length) ht
      rw [List.take_left, List.take_append_of_le_length hle] at htake
      rw [htake, List.length_take_of_le hle, List.take_append_drop]
    rw [List.drop_append_of_le_length hle] at he
    rcases List.mem_append.mp he with h1 | h2
    · exact hprev hpre_l e h1
    · exact hes e h2
  · have hgt : l.length ≤ l₀.length := Nat.le_of_not_le hle
    rw [List.drop_append, List.drop_eq_nil_of_le hgt, List.nil_append] at he
    exact hes e (List.mem_of_mem_drop he)

theorem EventTailFrom.mono {E : Type} {P Q : E → Prop} {l₀ l : List E} (tail : EventTailFrom P l₀ l) (still : ∀ {e}, P e → Q e) :
    EventTailFrom Q l₀ l :=
  fun from_ e inside => still (tail from_ e inside)

theorem EventTailFrom.snoc {E : Type} {P : E → Prop} {l₀ l : List E} {e : E}
    (hprev : EventTailFrom P l₀ l) (he : P e) : EventTailFrom P l₀ (l ++ [e]) :=
  hprev.append (fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact he)

theorem EventTailFrom.extract {E : Type} {P : E → Prop} {l₀ es : List E}
    (h : EventTailFrom P l₀ (l₀ ++ es)) : ∀ e ∈ es, P e := by
  intro e he
  have := h (List.prefix_append l₀ es) e
  rw [List.drop_left] at this
  exact this he

/-- Any relation whose log tail after `l₀` contains only events satisfying `P`. -/
def RelTailFrom {S E H : Type} (P : E → Prop) (Rel : S → List E → List H → Prop) (l₀ : List E)
    (s : S) (l : List E) (h : List H) : Prop :=
  Rel s l h ∧ EventTailFrom P l₀ l

/-- A Link relation whose log tail after `l₀` contains only normal Link events. -/
abbrev LinkNormalFrom {S H : Type} (Rel : S → List LinkConfigEv → List H → Prop)
    (l₀ : List LinkConfigEv) : S → List LinkConfigEv → List H → Prop :=
  RelTailFrom LinkEvNormal Rel l₀

/-- An IP relation whose log tail after `l₀` contains only quiet IP events. -/
abbrev IpQuietFrom (apart : Prop) {S H : Type} (Rel : S → List IpNativeRoutedEv → List H → Prop)
    (l₀ : List IpNativeRoutedEv) : S → List IpNativeRoutedEv → List H → Prop :=
  RelTailFrom (IpEvQuiet apart) Rel l₀

theorem RelTailFrom.step {S E H : Type} {P : E → Prop} {Rel : S → List E → List H → Prop}
    {l₀ l es : List E} {s : S} {h : List H}
    (hprev : EventTailFrom P l₀ l) (hrel : Rel s (l ++ es) h) (hes : ∀ e ∈ es, P e) :
    RelTailFrom P Rel l₀ s (l ++ es) h :=
  ⟨hrel, hprev.append hes⟩

#print axioms EventTailFrom.append
#print axioms EventTailFrom.extract

end StackGlue.Poll
