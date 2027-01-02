import RfcFormIpHostDraws4Owed
import RfcFormIpHostDraws4Prefix

/-! Along every run of `StepDraws4`, the record's waiting messages match the
messages owed one for one, each IPv4 one with the place of its own draw
(`places4_runs`). So every IPv4 message that leaves by `out` leaves at its
place (`draws4_out_placed`). -/

open Machines

namespace FictionetSpec.Ip.Host.Whole

/-- The owed message `f` has the place `w` in `drawn`: an IPv4 one a place
whose draw is the datagram it is, an IPv6 one none. -/
def Placed4 (ch : Choices) (drawn : List Ipv4Datagram) (f : StackBoundary.Frame) (w : Option Nat) :
    Prop :=
  match owedDatagram4 ch f with
  | some d => ∃ p, w = some p ∧ drawn[p]? = some d
  | none => w = none

/-- The record's waiting messages match the messages owed one for one. -/
def Places4 (ch : Choices) (q : State) (a : Draws4) : Prop :=
  List.Forall₂ (Placed4 ch a.drawn) q.owed a.waiting

theorem owedDatagram4_bytes {ch : Choices} {f g : StackBoundary.Frame} (h : g.bytes = f.bytes) :
    owedDatagram4 ch g = owedDatagram4 ch f := by
  simp only [owedDatagram4, h]

theorem placed4_bytes {ch : Choices} {drawn : List Ipv4Datagram} {f g : StackBoundary.Frame}
    {w : Option Nat} (h : g.bytes = f.bytes) (p : Placed4 ch drawn f w) : Placed4 ch drawn g w := by
  unfold Placed4 at p ⊢
  rw [owedDatagram4_bytes h]
  exact p

theorem placed4_mono {ch : Choices} {drawn drawn' : List Ipv4Datagram} {f : StackBoundary.Frame}
    {w : Option Nat} (pre : drawn <+: drawn') (h : Placed4 ch drawn f w) : Placed4 ch drawn' f w := by
  unfold Placed4 at h ⊢
  cases hd : owedDatagram4 ch f with
  | none =>
      simp only [hd] at h ⊢
      exact h
  | some d =>
      simp only [hd] at h ⊢
      obtain ⟨p, rfl, hp⟩ := h
      obtain ⟨t, rfl⟩ := pre
      exact ⟨p, rfl, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hp).1]; exact hp⟩

theorem forall₂_append' {α β : Type} {R : α → β → Prop} {l₁ l₂ : List α} {m₁ m₂ : List β}
    (h₁ : List.Forall₂ R l₁ m₁) (h₂ : List.Forall₂ R l₂ m₂) : List.Forall₂ R (l₁ ++ l₂) (m₁ ++ m₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons r _ ih => exact List.Forall₂.cons r ih

theorem places4_owe_list (ch : Choices) :
    ∀ (fs o : List StackBoundary.Frame) (a : Draws4),
      List.Forall₂ (Placed4 ch a.drawn) o a.waiting →
      List.Forall₂ (Placed4 ch (a.owe ch fs).drawn) (o ++ fs) (a.owe ch fs).waiting
  | [], o, a, h => by
      simp only [List.append_nil]
      exact h
  | f :: fs, o, a, h => by
      have one : List.Forall₂ (Placed4 ch (a.oweOne ch f).drawn) (o ++ [f]) (a.oweOne ch f).waiting := by
        unfold Draws4.oweOne
        cases hd : owedDatagram4 ch f with
        | none =>
            simp only []
            exact forall₂_append' h (List.Forall₂.cons (by simp only [Placed4, hd]) List.Forall₂.nil)
        | some d =>
            simp only []
            exact forall₂_append'
              (List.Forall₂.imp (fun _ _ p => placed4_mono (List.prefix_append _ _) p) h)
              (List.Forall₂.cons (by simp only [Placed4, hd]; exact ⟨a.drawn.length, rfl, by simp⟩)
                List.Forall₂.nil)
      have := places4_owe_list ch fs (o ++ [f]) (a.oweOne ch f) one
      simp only [List.append_assoc, List.singleton_append] at this
      exact this

theorem places4_bytes {ch : Choices} {drawn : List Ipv4Datagram} {o X : List StackBoundary.Frame}
    {w : List (Option Nat)} (inv : List.Forall₂ (Placed4 ch drawn) o w)
    (hX : List.Forall₂ (fun f g : StackBoundary.Frame => g.bytes = f.bytes) o X) :
    List.Forall₂ (Placed4 ch drawn) X w := by
  induction inv generalizing X with
  | nil =>
      cases hX
      exact List.Forall₂.nil
  | cons r _ ih =>
      cases hX with
      | cons hb t => exact List.Forall₂.cons (placed4_bytes hb r) (ih t)

theorem places4_keep {ch : Choices} {a : Draws4} {o o' : List StackBoundary.Frame} (h : o' = o)
    (inv : List.Forall₂ (Placed4 ch a.drawn) o a.waiting) :
    List.Forall₂ (Placed4 ch (a.owe ch []).drawn) o' (a.owe ch []).waiting := by
  subst h
  exact inv

theorem places4_owe {ch : Choices} {a : Draws4} {o o' fs : List StackBoundary.Frame}
    (h : o' = o ++ fs) (inv : List.Forall₂ (Placed4 ch a.drawn) o a.waiting) :
    List.Forall₂ (Placed4 ch (a.owe ch fs).drawn) o' (a.owe ch fs).waiting := by
  subst h
  exact places4_owe_list ch fs o a inv

theorem places4_reroute {ch : Choices} {a : Draws4} {o o' fs : List StackBoundary.Frame}
    (h : ∃ X, List.Forall₂ (fun f g : StackBoundary.Frame => g.bytes = f.bytes) o X ∧ o' = X ++ fs)
    (inv : List.Forall₂ (Placed4 ch a.drawn) o a.waiting) :
    List.Forall₂ (Placed4 ch (a.owe ch fs).drawn) o' (a.owe ch fs).waiting := by
  obtain ⟨X, hX, rfl⟩ := h
  exact places4_owe_list ch fs X a (places4_bytes inv hX)

theorem places4_grow {ch : Choices} {a a' : Draws4} {o o' : List StackBoundary.Frame} (h : o' = o)
    (pre : a.drawn <+: a'.drawn) (hw : a'.waiting = a.waiting)
    (inv : List.Forall₂ (Placed4 ch a.drawn) o a.waiting) :
    List.Forall₂ (Placed4 ch a'.drawn) o' a'.waiting := by
  subst h
  rw [hw]
  exact List.Forall₂.imp (fun _ _ p => placed4_mono pre p) inv

theorem places4_tail {ch : Choices} {a a' : Draws4} {o o' : List StackBoundary.Frame}
    {f : StackBoundary.Frame} (h : o = f :: o') (pre : a.drawn <+: a'.drawn)
    (hw : a'.waiting = a.waiting.tail) (inv : List.Forall₂ (Placed4 ch a.drawn) o a.waiting) :
    List.Forall₂ (Placed4 ch a'.drawn) o' a'.waiting := by
  subst h
  rw [hw]
  generalize a.waiting = ws at inv
  cases inv with
  | cons _ t => exact List.Forall₂.imp (fun _ _ p => placed4_mono pre p) t

/-- A fragment that can't go takes the rest of its datagram with it, and their places go too. -/
theorem places4_drop {ch : Choices} {a : Draws4} {o o' : List StackBoundary.Frame} {f : StackBoundary.Frame}
    (h : ∃ rest, o = f :: rest ∧ o' = rest.dropWhile laterFragment) (inv : List.Forall₂ (Placed4 ch a.drawn) o a.waiting) :
    List.Forall₂ (Placed4 ch a.drawn) o' (a.waiting.drop (o.length - o'.length)) := by
  obtain ⟨rest, rfl, rfl⟩ := h
  obtain ⟨gone, is⟩ : ∃ gone, f :: rest = gone ++ rest.dropWhile laterFragment :=
    ⟨f :: rest.takeWhile laterFragment, by rw [List.cons_append, List.takeWhile_append_dropWhile]⟩
  rw [is] at inv ⊢
  have tail := (List.forall₂_drop_append _ _ _ inv.flip).flip
  rwa [List.length_append, Nat.add_sub_cancel_right]

theorem places4_filter {ch : Choices} {a : Draws4} {o o' : List StackBoundary.Frame}
    (P : StackBoundary.Frame → Bool) (h : o' = o.filter P)
    (inv : List.Forall₂ (Placed4 ch a.drawn) o a.waiting) :
    List.Forall₂ (Placed4 ch a.drawn) o' (((o.zip a.waiting).filter fun p => P p.1).map (·.2)) := by
  subst h
  generalize a.waiting = ws at inv
  induction inv with
  | nil => exact List.Forall₂.nil
  | @cons x y xs ys r _ ih =>
      by_cases hp : P x = true
      · simp only [List.filter_cons, List.zip_cons_cons, hp, ↓reduceIte, List.map_cons]
        exact List.Forall₂.cons r ih
      · simp only [List.filter_cons, List.zip_cons_cons, hp]
        exact ih

theorem keptWaiting_cons_pos {P : StackBoundary.Frame → Prop} {f : StackBoundary.Frame}
    {o : List StackBoundary.Frame} {x : Option Nat} {w : List (Option Nat)} (hp : P f) :
    keptWaiting P (f :: o) (x :: w) = x :: keptWaiting P o w := by
  unfold keptWaiting
  simp [hp]

theorem keptWaiting_cons_neg {P : StackBoundary.Frame → Prop} {f : StackBoundary.Frame}
    {o : List StackBoundary.Frame} {x : Option Nat} {w : List (Option Nat)} (hp : ¬ P f) :
    keptWaiting P (f :: o) (x :: w) = keptWaiting P o w := by
  unfold keptWaiting
  simp [hp]

/-- What a check does for the places of the messages it goes through, it does for all that are owed. -/
theorem places4_each {ch : Choices} {drawn : List Ipv4Datagram} {stays : Bool → StackBoundary.Frame → Prop}
    {check : Bool → List StackBoundary.Frame → List StackBoundary.Frame → Prop} {o o' : List StackBoundary.Frame}
    (one : ∀ begun o o', check begun o o' → ∀ w, List.Forall₂ (Placed4 ch drawn) o w →
      List.Forall₂ (Placed4 ch drawn) o' (keptWaiting (stays begun) o w))
    (h : EachOwed check o o') {w : List (Option Nat)} (inv : List.Forall₂ (Placed4 ch drawn) o w) :
    List.Forall₂ (Placed4 ch drawn) o' (eachWaiting stays o w) := by
  obtain ⟨-, rest, others, front, back, rfl⟩ := h
  rw [← List.takeWhile_append_dropWhile (p := laterFragment) (l := o)] at inv
  exact List.rel_append (one _ _ _ front _ (List.forall₂_take_append _ _ _ inv.flip).flip)
    (one _ _ _ back _ (List.forall₂_drop_append _ _ _ inv.flip).flip)

theorem places4_revalidated6 {ch : Choices} {drawn : List Ipv4Datagram} {cfg : HostConfig}
    {st : HostPaths} {begun : Bool} {o o' : List StackBoundary.Frame} (h : Revalidated6 cfg st begun o o') :
    ∀ {w : List (Option Nat)}, List.Forall₂ (Placed4 ch drawn) o w →
      List.Forall₂ (Placed4 ch drawn) o' (keptWaiting (Stays6 cfg st begun) o w) := by
  induction h with
  | nil => intro w inv; cases inv; exact List.Forall₂.nil
  | keep4 v4 _ ih =>
      intro w inv
      cases inv with
      | cons r t =>
          rw [keptWaiting_cons_pos (Or.inl v4)]
          exact List.Forall₂.cons r (ih t)
  | keep6 _ packet held first _ ih =>
      intro w inv
      cases inv with
      | cons r t =>
          rw [keptWaiting_cons_pos (Or.inr ⟨packet, held, _, first⟩)]
          exact List.Forall₂.cons (placed4_bytes rfl r) (ih t)
  | @drop6 f _ _ v6 gone _ ih =>
      intro w inv
      cases inv with
      | cons _ t =>
          have hn : ¬ Stays6 cfg st begun f := by
            rintro (h4 | ⟨hp, hh, hf⟩)
            · exact v6 h4
            · rcases gone with g | g | g
              · exact g hp
              · exact g hh
              · exact g hf
          rw [keptWaiting_cons_neg hn]
          exact ih t

theorem places4_revalidated4 {ch : Choices} {drawn : List Ipv4Datagram} {cfg : HostConfig}
    {st : HostPaths} {begun : Bool} {o o' : List StackBoundary.Frame} (h : Revalidated4 cfg st begun o o') :
    ∀ {w : List (Option Nat)}, List.Forall₂ (Placed4 ch drawn) o w →
      List.Forall₂ (Placed4 ch drawn) o' (keptWaiting (Stays4 cfg st begun) o w) := by
  induction h with
  | nil => intro w inv; cases inv; exact List.Forall₂.nil
  | keep6 v6 _ ih =>
      intro w inv
      cases inv with
      | cons r t =>
          rw [keptWaiting_cons_pos (Or.inl v6)]
          exact List.Forall₂.cons r (ih t)
  | keep4 _ held first _ ih =>
      intro w inv
      cases inv with
      | cons r t =>
          rw [keptWaiting_cons_pos (Or.inr ⟨held, _, first⟩)]
          exact List.Forall₂.cons (placed4_bytes rfl r) (ih t)
  | @drop4 f _ _ v4 gone _ ih =>
      intro w inv
      cases inv with
      | cons _ t =>
          have hn : ¬ Stays4 cfg st begun f := by
            rintro (h6 | ⟨hh, hf⟩)
            · exact h6 v4
            · rcases gone with g | g
              · exact g hh
              · exact g hf
          rw [keptWaiting_cons_neg hn]
          exact ih t

/-- A step of `StepDraws4` keeps the record's waiting messages matched to the
messages owed. -/
theorem places4_step {keeps : State → Draws4 → Prop} {H : Hosts} {ch : Choices} {q q' : State}
    {a a' : Draws4} {e : Ev} (inv : Places4 ch q a)
    (s : StepDraws4 keeps H ch (q, a) e (q', a')) : Places4 ch q' a' := by
  obtain ⟨⟨q₁, step, rfl⟩, rfl, -⟩ := s
  unfold Places4 at inv ⊢
  cases e with
  | send4 now clockMs req r frames u =>
      exact places4_grow (a := a) (owed_send4 H ch { q with sent4 := [] } q₁ now clockMs req r frames u step)
        (draws4_send_prefix _ _).1 (draws4_send_waiting _ _) inv
  | out now f =>
      exact places4_tail (a := a) (owed_out H ch { q with sent4 := [] } q₁ now f step) (draws4_out_prefix _ _).1
        (draws4_out_waiting _ _) inv
  | outUnsent f why =>
      exact places4_drop (a := a) (owed_outUnsent H ch { q with sent4 := [] } q₁ f why step) inv
  | outTooBig now f =>
      exact places4_drop (a := a) (owed_outTooBig H ch { q with sent4 := [] } q₁ now f step) inv
  | linkUnreachable nextHop silent =>
      exact places4_filter (fun f => decide (f.nextHop ≠ nextHop))
        (owed_linkUnreachable H ch { q with sent4 := [] } q₁ nextHop silent step) inv
  | linkMtu l =>
      simp only [Draws4.next]
      split
      · rename_i hc
        rcases owed_linkMtu H ch { q with sent4 := [] } q₁ l step with ⟨-, ho⟩ | ⟨hn, -⟩
        · have ho' : q₁.owed = q.owed := ho
          show List.Forall₂ (Placed4 ch a.drawn) q₁.owed a.waiting
          rw [ho']
          exact inv
        · exact absurd hc hn
      · rename_i hc
        rcases owed_linkMtu H ch { q with sent4 := [] } q₁ l step with ⟨he, -⟩ | ⟨-, hr⟩
        · exact absurd he hc
        · exact places4_each (check := Revalidated6 _ _) (fun _ _ _ kept _ => places4_revalidated6 kept) hr inv
  | linkAddress r =>
      simp only [Draws4.next]
      split
      · rename_i hc
        rcases owed_linkAddress H ch { q with sent4 := [] } q₁ r step with ⟨-, ho⟩ | ⟨hn, -⟩
        · have ho' : q₁.owed = q.owed := ho
          show List.Forall₂ (Placed4 ch a.drawn) q₁.owed a.waiting
          rw [ho']
          exact inv
        · exact absurd hc hn
      · rename_i hc
        rcases owed_linkAddress H ch { q with sent4 := [] } q₁ r step with ⟨he, -⟩ | ⟨-, hr⟩
        · exact absurd he hc
        · exact places4_each (check := Revalidated6 _ _) (fun _ _ _ kept _ => places4_revalidated6 kept) hr inv
  | setGateway4 gateway learned =>
      exact places4_each (check := Revalidated4 _ _) (fun _ _ _ kept _ => places4_revalidated4 kept)
        (owed_setGateway4 H ch { q with sent4 := [] } q₁ gateway learned step) inv
  | icmp4 now p link out act owe =>
      exact places4_reroute (owed_icmp4 H ch { q with sent4 := [] } q₁ now p link out act owe step) inv
  | completeReasmIcmp4 now k full link out act owe =>
      exact places4_reroute (owed_completeReasmIcmp4 H ch { q with sent4 := [] } q₁ now k full link out act owe step) inv
  | recv4 p link out => exact places4_keep (owed_recv4 H ch { q with sent4 := [] } q₁ p link out step) inv
  | recv6 p group out => exact places4_keep (owed_recv6 H ch { q with sent4 := [] } q₁ p group out step) inv
  | reject6 now p group e owe => exact places4_owe (owed_reject6 H ch { q with sent4 := [] } q₁ now p group e owe step) inv
  | icmp6 now p group out act owe => exact places4_owe (owed_icmp6 H ch { q with sent4 := [] } q₁ now p group out act owe step) inv
  | handBack4 now p link why owe => exact places4_owe (owed_handBack4 H ch { q with sent4 := [] } q₁ now p link why owe step) inv
  | handBack6 now p link why owe => exact places4_owe (owed_handBack6 H ch { q with sent4 := [] } q₁ now p link why owe step) inv
  | send4Unsent now clockMs req why nextHop bytes tos => exact places4_keep (owed_send4Unsent H ch { q with sent4 := [] } q₁ now clockMs req why nextHop bytes tos step) inv
  | send4Refused now clockMs req why => exact places4_keep (owed_send4Refused H ch { q with sent4 := [] } q₁ now clockMs req why step) inv
  | send6 now req frames u => exact places4_keep (owed_send6 H ch { q with sent4 := [] } q₁ now req frames u step) inv
  | send6Unsent now req why nextHop bytes tos => exact places4_keep (owed_send6Unsent H ch { q with sent4 := [] } q₁ now req why nextHop bytes tos step) inv
  | send6Refused req why => exact places4_keep (owed_send6Refused H ch { q with sent4 := [] } q₁ req why step) inv
  | errorBack protocol e => exact places4_keep (owed_errorBack H ch { q with sent4 := [] } q₁ protocol e step) inv
  | frag4 now p link => exact places4_keep (owed_frag4 H ch { q with sent4 := [] } q₁ now p link step) inv
  | discardOverlap4 now p link => exact places4_keep (owed_discardOverlap4 H ch { q with sent4 := [] } q₁ now p link step) inv
  | completeReasm4 k full link out => exact places4_keep (owed_completeReasm4 H ch { q with sent4 := [] } q₁ k full link out step) inv
  | dropReasm4 k => exact places4_keep (owed_dropReasm4 H ch { q with sent4 := [] } q₁ k step) inv
  | expireReasm4 now k owe => exact places4_owe (owed_expireReasm4 H ch { q with sent4 := [] } q₁ now k owe step) inv
  | frag6 now p group position field => exact places4_keep (owed_frag6 H ch { q with sent4 := [] } q₁ now p group position field step) inv
  | completeReasm6 k full group out => exact places4_keep (owed_completeReasm6 H ch { q with sent4 := [] } q₁ k full group out step) inv
  | completeReasmIcmp6 now k full group out act owe => exact places4_owe (owed_completeReasmIcmp6 H ch { q with sent4 := [] } q₁ now k full group out act owe step) inv
  | completeReasmFrag6 now k full group position field => exact places4_keep (owed_completeReasmFrag6 H ch { q with sent4 := [] } q₁ now k full group position field step) inv
  | completeReasmReject6 now k full group e owe => exact places4_owe (owed_completeReasmReject6 H ch { q with sent4 := [] } q₁ now k full group e owe step) inv
  | dropReasm6 k => exact places4_keep (owed_dropReasm6 H ch { q with sent4 := [] } q₁ k step) inv
  | releaseHeld now k packet4 => exact places4_keep (owed_releaseHeld H ch { q with sent4 := [] } q₁ now k packet4 step) inv
  | expireReasm6 now k owe => exact places4_owe (owed_expireReasm6 H ch { q with sent4 := [] } q₁ now k owe step) inv
  | advice sense k => exact places4_keep (owed_advice H ch { q with sent4 := [] } q₁ sense k step) inv
  | linkFailure f => exact places4_keep (owed_linkFailure H ch { q with sent4 := [] } q₁ f step) inv
  | raise now k pmtu => exact places4_keep (owed_raise H ch { q with sent4 := [] } q₁ now k pmtu step) inv
  | forget now k => exact places4_keep (owed_forget H ch { q with sent4 := [] } q₁ now k step) inv
  | maxSizes k mmsR mmsS => exact places4_keep (owed_maxSizes H ch { q with sent4 := [] } q₁ k mmsR mmsS step) inv
  | setAcquiring4 acquiring => exact places4_keep (owed_setAcquiring4 H ch { q with sent4 := [] } q₁ acquiring step) inv
  | setLoopback loopback => exact places4_keep (owed_setLoopback H ch { q with sent4 := [] } q₁ loopback step) inv
  | setReassemblyTimeout ms ok => exact places4_keep (owed_setReassemblyTimeout H ch { q with sent4 := [] } q₁ ms ok step) inv
  | setAnyIp on => exact places4_keep (owed_setAnyIp H ch { q with sent4 := [] } q₁ on step) inv
  | refused lost no => exact places4_keep (owed_refused H ch { q with sent4 := [] } q₁ lost no step) inv
  | pathTooBig now r => exact places4_keep (owed_pathTooBig H ch { q with sent4 := [] } q₁ now r step) inv
  | age now keep4 keep6 => exact places4_keep (owed_age H ch { q with sent4 := [] } q₁ now keep4 keep6 step) inv

/-- Along every run of `StepDraws4`, the record's waiting messages match the
messages owed one for one, each IPv4 one with the place of its own draw. -/
theorem places4_runs {keeps : State → Draws4 → Prop} {H : Hosts} {ch : Choices} {log : List Ev}
    {p : State × Draws4} (h : Rfc.Runs (StartDraws4 H) (StepDraws4 keeps H ch) log p) :
    Places4 ch p.1 p.2 := by
  induction h with
  | @nil p start =>
      obtain ⟨q, a⟩ := p
      obtain ⟨init, -, rfl⟩ := start
      unfold Places4
      rw [init.2.1]
      exact List.Forall₂.nil
  | @snoc log p p' e _ step ih =>
      obtain ⟨q, a⟩ := p
      obtain ⟨q', a'⟩ := p'
      exact places4_step ih step

/-- An IPv4 message that leaves by `out` in a run leaves at the place of its
own draw: the first waiting place is that of the message, and its draw is the
datagram the message is, and that datagram is the one `Step` puts on the list
of IPv4 datagrams sent. So `Draws4.out` takes its first arm for every IPv4
message that leaves, and records the place of the datagram that left. -/
theorem draws4_out_placed {keeps : State → Draws4 → Prop} {H : Hosts} {ch : Choices}
    {log : List Ev} {q q' : State} {a a' : Draws4} {now : Nat} {f : StackBoundary.Frame}
    (run : Rfc.Runs (StartDraws4 H) (StepDraws4 keeps H ch) log (q, a))
    (s : StepDraws4 keeps H ch (q, a) (.out now f) (q', a'))
    (left : q'.sent4.drop q.sent4.length ≠ []) :
    ∃ p d, a.waiting.head? = some (some p) ∧ a.drawn[p]? = some d ∧ owedDatagram4 ch f = some d ∧
      q'.sent4.drop q.sent4.length = [(now, (H.now q).mdl, d)] := by
  have inv := places4_runs run
  obtain ⟨⟨q₁, step, rfl⟩, -, -⟩ := s
  simp only [List.drop_left]
  simp only [List.drop_left] at left
  simp only [HostStep, Step] at step
  obtain ⟨rest, paths, ho, -, -, -, -, -, hif⟩ := step
  split at hif
  · subst hif
    simp at left
  · rename_i h6
    obtain ⟨d, hd, -, rfl⟩ := hif
    have h0 : d.header.fragmentOffset.toNat = 0 := by
      by_contra h0
      simp [h0] at left
    have hdf : owedDatagram4 ch f = some d := by
      simp [owedDatagram4, h6, hd, h0]
    have hsent : (if d.header.fragmentOffset.toNat = 0 then
        [(now, (H.now { q with sent4 := [] }).mdl, d)] else []) = [(now, (H.now q).mdl, d)] := by
      simp [h0, Hosts.now]
    have ho' : q.owed = f :: rest := ho
    unfold Places4 at inv
    simp only at inv
    rw [ho'] at inv
    generalize hw : a.waiting = ws at inv
    cases inv with
    | cons hp _ =>
        rename_i w _
        unfold Placed4 at hp
        simp only [hdf] at hp
        obtain ⟨p, rfl, hp⟩ := hp
        exact ⟨p, d, rfl, hp, hdf, by simpa using hsent⟩

end FictionetSpec.Ip.Host.Whole
