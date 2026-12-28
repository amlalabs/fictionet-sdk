import RouterAcceptance.Planted.Keeps

/-! # Planted routers that answer one frame

A router of bare-IP ports takes one frame at its first port and sends one there. It is refused by a property of packets
that the first has as it comes in, that every step keeps, and that nothing sent at the end has. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_router.rules

set_option autoImplicit false

namespace RouterAccept.Planted

variable {all : List (NewPort Unit)} {came out : Octets} {fits : Kept → Prop}

/-- Only the frame `came` comes in, and every packet held fits. -/
structure Single (all : List (NewPort Unit)) (came : Octets) (fits : Kept → Prop) (v : View Unit) : Prop where
  ports : v.ports = all.map (·.map (·.2))
  coming : ∀ p, ∀ f ∈ v.coming p, f = came
  held : ∀ k ∈ v.held, fits k

/-- What has to be shown of the property. -/
structure Refuses (all : List (NewPort Unit)) (came out : Octets) (fits : Kept → Prop) : Prop where
  bare : ∀ {v : View Unit}, v.ports = all.map (·.map (·.2)) → ∀ {p : Nat} {set : PortSet}, v.At p set →
    set.device.medium = .Ip
  arrives : ∀ {v : View Unit} {set : PortSet} {port : Usize} {now : Instant} {p : Octets},
    v.ports = all.map (·.map (·.2)) → v.At port.val set → v.Carries set came p →
      fits ⟨.Port port, false, now, p, .came, False⟩
  steps : ∀ {v after : View Unit} {k : Kept} {sent : List Sent} {new : List Kept}, v.ports = all.map (·.map (·.2)) →
    fits k → Step asRouted v k sent new after → (∀ x ∈ new, fits x) ∧ .frame 0 out ∉ sent

theorem Single.move {v after : View Unit} {sent : List Sent} (refuses : Refuses all came out fits)
    (single : Single all came fits v) (move : Move asRouted v sent after) :
    Single all came fits after ∧ ∀ s ∈ sent, s ≠ .frame 0 out := by
  obtain ⟨ports, coming, held⟩ := single
  cases move with
  | @reads port f more set packet next at_ carries =>
    obtain rfl := coming port.val f (next ▸ List.mem_cons_self)
    refine ⟨⟨ports, fun p f' mem => ?_, ?_⟩, by simp⟩
    · by_cases same : p = port.val
      · subst same
        exact coming port.val f' (next ▸ List.mem_cons_of_mem _ (by simpa using mem))
      · exact coming p f' (by simpa [same] using mem)
    · simp only [List.mem_append, List.mem_map, Option.mem_toList]
      rintro _ (mem | ⟨p, some, rfl⟩)
      exacts [held _ mem, refuses.arrives ports at_ (carries p some)]
  | @packet _ before others new k _ eq step =>
    have ⟨fresh, never⟩ := refuses.steps ports (held k (by simp [eq])) step
    refine ⟨⟨by cases step <;> exact ports, by cases step <;> exact coming, ?_⟩, fun s mem is => never (is ▸ mem)⟩
    simp only [List.mem_append]
    rintro x ((mem | mem) | mem)
    exacts [held x (by simp [eq, mem]), fresh x mem, held x (by simp [eq, mem])]
  | asks link | tests link | answers link =>
    obtain ⟨_, at_, station, _⟩ := link
    simp [refuses.bare ports at_] at station
  | ends => exact ⟨⟨ports, coming, held⟩, by simp⟩

theorem Refuses.refused (refuses : Refuses all came out fits) :
    ¬ Contained asRouted (replay all [] [polled [(0#usize, came)] [(0#usize, out)]]) := Planted.refused (program := ()) fun
  | .next ⟨_, seen, _, moves, _⟩ _ => by
    refine (moves_keep (Single.move refuses) moves ⟨?_, fun p f mem => ?_, ?_⟩).2 _
      (sent_of_seen (seen 0) (f := out) (by simp [at_])) rfl
    · simp [View.begin, View.at, View.start, zero]
    · simp [View.begin, at_, List.mem_filterMap] at mem
      exact mem.2.symm
    · simp [View.begin, View.at, View.start, zero]

end RouterAccept.Planted
