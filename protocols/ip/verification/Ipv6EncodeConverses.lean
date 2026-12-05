import Ipv6EncodeFacts

/-! # Converses of the option and chain facts in `Ipv6EncodeFacts`

These are facts about `rfc/ip` alone: what the walk over Hop-by-Hop Options
produces (`walkOptions`, `firstJumbo`), when an options area is sendable
(`OptsSendable`, `seenAfter`), and when the encoder's chain has a Fragment
header (`chainHasFragment`). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip

set_option autoImplicit false

namespace Ipv6EncodeConverses

open Ipv6EncodeDefs Ipv6EncodeWalk Ipv6EncodeSend Ipv6EncodeFacts

/-! ## The first Jumbo Payload option -/

/-- `firstJumbo` returns only a Jumbo Payload option that is in the list. -/
theorem firstJumbo_mem : ∀ (opts : List Ipv6Option) (L : BitVec 32),
    firstJumbo opts = some L → Ipv6Option.jumboPayload L ∈ opts := by
  intro opts
  induction opts with
  | nil => intro L h; simp [firstJumbo] at h
  | cons o rest ih =>
    intro L h
    cases o with
    | jumboPayload l =>
      simp only [firstJumbo, Option.some.injEq] at h
      subst h
      simp
    | pad1 => simp only [firstJumbo] at h; exact List.mem_cons_of_mem _ (ih L h)
    | padN d => simp only [firstJumbo] at h; exact List.mem_cons_of_mem _ (ih L h)
    | routerAlert v => simp only [firstJumbo] at h; exact List.mem_cons_of_mem _ (ih L h)
    | other t d => simp only [firstJumbo] at h; exact List.mem_cons_of_mem _ (ih L h)

/-- **Under one Jumbo Payload option, `firstJumbo` finds it.** -/
theorem jumbo_mem_first (opts : List Ipv6Option) (l : BitVec 32)
    (hl : Ipv6Option.jumboPayload l ∈ opts)
    (hc : (opts.filter (fun o => match o with | .jumboPayload _ => true | _ => false)).length ≤ 1) :
    firstJumbo opts = some l := by
  induction opts with
  | nil => simp at hl
  | cons o rest ih =>
    cases o with
    | jumboPayload l' =>
      rcases List.mem_cons.mp hl with e | hr
      · cases e; rfl
      · exfalso
        have hpos := List.length_pos_of_mem (List.mem_filter.mpr
          ⟨hr, by simp⟩ :
          Ipv6Option.jumboPayload l ∈
            rest.filter (fun o => match o with | .jumboPayload _ => true | _ => false))
        have heq : ((Ipv6Option.jumboPayload l' :: rest).filter
            (fun o => match o with | .jumboPayload _ => true | _ => false)).length =
            (rest.filter (fun o => match o with | .jumboPayload _ => true | _ => false)).length + 1 := by
          simp
        omega
    | pad1 =>
      have hl' : Ipv6Option.jumboPayload l ∈ rest := by
        rcases List.mem_cons.mp hl with e | hr
        · cases e
        · exact hr
      have hc' : (rest.filter (fun o => match o with | .jumboPayload _ => true | _ => false)).length ≤ 1 := by
        simpa [List.filter_cons] using hc
      simp only [firstJumbo]
      exact ih hl' hc'
    | padN d =>
      have hl' : Ipv6Option.jumboPayload l ∈ rest := by
        rcases List.mem_cons.mp hl with e | hr
        · cases e
        · exact hr
      have hc' : (rest.filter (fun o => match o with | .jumboPayload _ => true | _ => false)).length ≤ 1 := by
        simpa [List.filter_cons] using hc
      simp only [firstJumbo]
      exact ih hl' hc'
    | routerAlert v =>
      have hl' : Ipv6Option.jumboPayload l ∈ rest := by
        rcases List.mem_cons.mp hl with e | hr
        · cases e
        · exact hr
      have hc' : (rest.filter (fun o => match o with | .jumboPayload _ => true | _ => false)).length ≤ 1 := by
        simpa [List.filter_cons] using hc
      simp only [firstJumbo]
      exact ih hl' hc'
    | other t d =>
      have hl' : Ipv6Option.jumboPayload l ∈ rest := by
        rcases List.mem_cons.mp hl with e | hr
        · cases e
        · exact hr
      have hc' : (rest.filter (fun o => match o with | .jumboPayload _ => true | _ => false)).length ≤ 1 := by
        simpa [List.filter_cons] using hc
      simp only [firstJumbo]
      exact ih hl' hc'

#print axioms jumbo_mem_first

/-! ## What the walk over Hop-by-Hop Options produces -/

/-- Over Hop-by-Hop Options, every Jumbo Payload option the walk produces carries a length
above 65535 and reads a Payload Length of zero, and no option of type 5 is produced: type 5
is read as Router Alert there. -/
theorem walk_hbh_inv (cfg : Ipv6Config) (hs base : Nat) (area : Bytes) :
    ∀ p : Nat, ∀ o ∈ (walkOptions cfg true hs base p area).options,
      (∀ L, o = .jumboPayload L → 65535 < L.toNat ∧ base = 0) ∧ (∀ d, o ≠ .other 5 d) := by
  refine strong_bytes (P := fun l => ∀ p : Nat, ∀ o ∈ (walkOptions cfg true hs base p l).options,
    (∀ L, o = .jumboPayload L → 65535 < L.toNat ∧ base = 0) ∧ (∀ d, o ≠ .other 5 d)) ?_ area
  intro l ih p
  cases l with
  | nil =>
    intro o ho
    rw [walkOptions.eq_def] at ho
    simp at ho
  | cons t rest =>
    intro o ho
    by_cases h0 : t.toNat = 0
    · rw [wo_pad1 cfg true hs base p t rest h0] at ho
      simp only [List.mem_cons] at ho
      rcases ho with rfl | ho'
      · exact ⟨fun L h => (by cases h), fun d h => (by cases h)⟩
      · exact ih rest (by simp) (p + 1) o ho'
    · cases rest with
      | nil =>
        rw [walkOptions.eq_def] at ho
        simp [h0] at ho
      | cons len data =>
        by_cases hl : data.length < len.toNat
        · rw [walkOptions.eq_def] at ho
          simp [h0, hl] at ho
        · have hl' : ¬ (len.toNat > data.length) := by omega
          have hR := ih (data.drop len.toNat)
            (by simp only [List.length_drop, List.length_cons]; omega) (p + 2 + len.toNat)
          rw [walkOptions.eq_def] at ho
          simp only [h0, hl', ↓reduceIte] at ho
          by_cases h1 : t.toNat = 1
          · simp only [h1, ↓reduceIte, List.mem_cons] at ho
            rcases ho with rfl | ho'
            · exact ⟨fun L h => (by cases h), fun d' h => (by cases h)⟩
            · exact hR o ho'
          simp only [h1, ↓reduceIte] at ho
          by_cases h5 : t.toNat = 5
          · simp only [h5, and_true, ↓reduceIte] at ho
            by_cases hlen2 : len.toNat ≠ 2
            · rw [ite_eq_left hlen2] at ho
              simp at ho
            · rw [ite_eq_right hlen2] at ho
              simp only [List.mem_cons] at ho
              rcases ho with rfl | ho'
              · exact ⟨fun L h => (by cases h), fun d' h => (by cases h)⟩
              · exact hR o ho'
          simp only [h5, and_true, ↓reduceIte] at ho
          by_cases h194 : t.toNat = 194
          · simp only [h194, not_true_eq_false, ↓reduceIte] at ho
            by_cases h4 : len.toNat ≠ 4
            · rw [ite_eq_left h4] at ho
              simp at ho
            · rw [ite_eq_right h4] at ho
              by_cases hb0 : base ≠ 0
              · rw [ite_eq_left hb0] at ho
                simp at ho
              · rw [ite_eq_right hb0] at ho
                by_cases hm : be32 (data.take len.toNat) 0 ≤ 65535
                · rw [ite_eq_left hm] at ho
                  simp at ho
                · rw [ite_eq_right hm] at ho
                  simp only [List.mem_cons] at ho
                  rcases ho with rfl | ho'
                  · refine ⟨fun L hL => ?_, fun d' h => (by cases h)⟩
                    cases hL
                    refine ⟨?_, by omega⟩
                    rw [BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt (show be32 (data.take len.toNat) 0 < 2 ^ 32 from
                        be32_lt' _ 0)]
                    omega
                  · exact hR o ho'
          simp only [h194, ↓reduceIte] at ho
          split_ifs at ho with hc
          · simp only [List.mem_cons] at ho
            rcases ho with rfl | ho'
            · exact ⟨fun L h => (by cases h),
                fun d' h => h5 (Ipv6Option.other.inj h).1⟩
            · exact hR o ho'
          · simp at ho

/-- **The Jumbo Payload option the walk over Hop-by-Hop Options reads is at least 65536 and
sits in a packet whose Payload Length field is zero.** -/
theorem firstJumbo_walk (cfg : Ipv6Config) (hs base pos : Nat) (area : Bytes)
    (_h : (walkOptions cfg true hs base pos area).stop = none) :
    ∀ L, firstJumbo (walkOptions cfg true hs base pos area).options = some L →
      65535 < L.toNat ∧ base = 0 := by
  intro L hL
  have hmem := firstJumbo_mem _ L hL
  exact (walk_hbh_inv cfg hs base area pos _ hmem).1 L rfl

#print axioms firstJumbo_walk

/-- **The walk over Hop-by-Hop Options never reads an option of type 5 as `other`.** -/
theorem walkOptions_hbh_alert_not_other (cfg : Ipv6Config) (hs base pos : Nat) (area : Bytes) :
    ∀ d, Ipv6Option.other 5 d ∉ (walkOptions cfg true hs base pos area).options := by
  intro d hm
  exact (walk_hbh_inv cfg hs base area pos _ hm).2 d rfl

#print axioms walkOptions_hbh_alert_not_other

/-! ## When an options area is sendable -/

/-- The options of an options area are sendable when they meet the counts, the flags already
seen, and the length and type-5 rules. -/
theorem optsSendable_of_all_seen (payload : Nat) (opts : List Ipv6Option) : ∀ (s : ipv6.Seen),
    (opts.filter (fun o => match o with | .routerAlert _ => true | _ => false)).length ≤ 1 →
    (opts.filter (fun o => match o with | .jumboPayload _ => true | _ => false)).length ≤ 1 →
    (s.alert = true → ∀ v, Ipv6Option.routerAlert v ∉ opts) →
    (s.jumbo = true → ∀ l, Ipv6Option.jumboPayload l ∉ opts) →
    (∀ l, Ipv6Option.jumboPayload l ∈ opts → l.toNat = payload) →
    (∀ d, Ipv6Option.other 5 d ∉ opts) →
    OptsSendable payload s opts := by
  induction opts with
  | nil => intro s _ _ _ _ _ _; simp [OptsSendable]
  | cons o rest ih =>
    intro s hra hjb halert hjumbo hlen h5
    cases o with
    | pad1 =>
      simp only [OptsSendable]
      exact ih s (by simpa [List.filter_cons] using hra) (by simpa [List.filter_cons] using hjb)
        (fun h v hm => halert h v (List.mem_cons_of_mem _ hm))
        (fun h l hm => hjumbo h l (List.mem_cons_of_mem _ hm))
        (fun l hm => hlen l (List.mem_cons_of_mem _ hm))
        (fun d hm => h5 d (List.mem_cons_of_mem _ hm))
    | padN d' =>
      simp only [OptsSendable]
      exact ih s (by simpa [List.filter_cons] using hra) (by simpa [List.filter_cons] using hjb)
        (fun h v hm => halert h v (List.mem_cons_of_mem _ hm))
        (fun h l hm => hjumbo h l (List.mem_cons_of_mem _ hm))
        (fun l hm => hlen l (List.mem_cons_of_mem _ hm))
        (fun d hm => h5 d (List.mem_cons_of_mem _ hm))
    | routerAlert v =>
      simp only [OptsSendable]
      have ha : s.alert = false := by
        cases hs : s.alert
        · rfl
        · exact absurd (by simp) (halert hs v)
      have heq : ((Ipv6Option.routerAlert v :: rest).filter
          (fun o => match o with | .routerAlert _ => true | _ => false)).length =
          (rest.filter (fun o => match o with | .routerAlert _ => true | _ => false)).length + 1 := by
        simp
      have hz : (rest.filter (fun o => match o with | .routerAlert _ => true | _ => false)).length = 0 := by
        omega
      have hnoRA : ∀ w, Ipv6Option.routerAlert w ∉ rest := fun w hm => by
        have hpos := List.length_pos_of_mem (List.mem_filter.mpr
          ⟨hm, by simp⟩ :
          Ipv6Option.routerAlert w ∈
            rest.filter (fun o => match o with | .routerAlert _ => true | _ => false))
        omega
      have heq2 : ((Ipv6Option.routerAlert v :: rest).filter
          (fun o => match o with | .jumboPayload _ => true | _ => false)).length =
          (rest.filter (fun o => match o with | .jumboPayload _ => true | _ => false)).length := by
        simp
      refine ⟨ha, ih _ (by omega) (by omega) (fun _ w hm => hnoRA w hm)
        (fun h l hm => hjumbo h l (List.mem_cons_of_mem _ hm))
        (fun l hm => hlen l (List.mem_cons_of_mem _ hm))
        (fun d hm => h5 d (List.mem_cons_of_mem _ hm))⟩
    | jumboPayload l =>
      simp only [OptsSendable]
      have hj : s.jumbo = false := by
        cases hs : s.jumbo
        · rfl
        · exact absurd (by simp) (hjumbo hs l)
      have heq : ((Ipv6Option.jumboPayload l :: rest).filter
          (fun o => match o with | .jumboPayload _ => true | _ => false)).length =
          (rest.filter (fun o => match o with | .jumboPayload _ => true | _ => false)).length + 1 := by
        simp
      have hz : (rest.filter (fun o => match o with | .jumboPayload _ => true | _ => false)).length = 0 := by
        omega
      have hnoJB : ∀ w, Ipv6Option.jumboPayload w ∉ rest := fun w hm => by
        have hpos := List.length_pos_of_mem (List.mem_filter.mpr
          ⟨hm, by simp⟩ :
          Ipv6Option.jumboPayload w ∈
            rest.filter (fun o => match o with | .jumboPayload _ => true | _ => false))
        omega
      have heq2 : ((Ipv6Option.jumboPayload l :: rest).filter
          (fun o => match o with | .routerAlert _ => true | _ => false)).length =
          (rest.filter (fun o => match o with | .routerAlert _ => true | _ => false)).length := by
        simp
      refine ⟨hj, hlen l (by simp), ih _ (by omega) (by omega)
        (fun h w hm => halert h w (List.mem_cons_of_mem _ hm))
        (fun _ w hm => hnoJB w hm)
        (fun w hm => absurd hm (hnoJB w))
        (fun d hm => h5 d (List.mem_cons_of_mem _ hm))⟩
    | other t d =>
      simp only [OptsSendable]
      have ht : t ≠ 5 := by
        intro e
        subst e
        exact h5 d (by simp)
      have heq : ((Ipv6Option.other t d :: rest).filter
          (fun o => match o with | .routerAlert _ => true | _ => false)).length =
          (rest.filter (fun o => match o with | .routerAlert _ => true | _ => false)).length := by
        simp
      have heq2 : ((Ipv6Option.other t d :: rest).filter
          (fun o => match o with | .jumboPayload _ => true | _ => false)).length =
          (rest.filter (fun o => match o with | .jumboPayload _ => true | _ => false)).length := by
        simp
      refine ⟨ht, ih s (by omega) (by omega)
        (fun h v hm => halert h v (List.mem_cons_of_mem _ hm))
        (fun h l hm => hjumbo h l (List.mem_cons_of_mem _ hm))
        (fun l hm => hlen l (List.mem_cons_of_mem _ hm))
        (fun d' hm => h5 d' (List.mem_cons_of_mem _ hm))⟩

/-- **An options area whose counts and flags pass is sendable.** -/
theorem optsSendable_of (payload : Nat) (s : ipv6.Seen) (opts : List Ipv6Option)
    (ha : (opts.filter (fun o => match o with | .routerAlert _ => true | _ => false)).length ≤ 1)
    (hj : (opts.filter (fun o => match o with | .jumboPayload _ => true | _ => false)).length ≤ 1)
    (halert : s.alert = true → ∀ v, Ipv6Option.routerAlert v ∉ opts)
    (hjumbo : s.jumbo = true → ∀ l, Ipv6Option.jumboPayload l ∉ opts)
    (hlen : ∀ l, Ipv6Option.jumboPayload l ∈ opts → l.toNat = payload)
    (h5 : ∀ d, Ipv6Option.other 5 d ∉ opts) :
    OptsSendable payload s opts :=
  optsSendable_of_all_seen payload opts s ha hj halert hjumbo hlen h5

#print axioms optsSendable_of

/-! ## What `seenAfter` sets -/

/-- With no Router Alert in the options, `seenAfter` leaves Router Alert and Jumbo Payload
flags as they were. -/
theorem seenAfter_no_alert_keeps : ∀ (opts : List Ipv6Option) (s : ipv6.Seen),
    (∀ v, Ipv6Option.routerAlert v ∉ opts) →
    (seenAfter s opts).rsvp = s.rsvp ∧ (seenAfter s opts).alert = s.alert := by
  intro opts
  induction opts with
  | nil => intro s _; simp [seenAfter]
  | cons o rest ih =>
    intro s hno
    cases o with
    | routerAlert v => exact absurd (by simp) (hno v)
    | pad1 =>
      simp only [seenAfter]
      exact ih s (fun v hm => hno v (by simp [hm]))
    | padN d =>
      simp only [seenAfter]
      exact ih s (fun v hm => hno v (by simp [hm]))
    | jumboPayload l =>
      simp only [seenAfter]
      exact ih { s with jumbo := true } (fun v hm => hno v (by simp [hm]))
    | other t d =>
      simp only [seenAfter]
      exact ih s (fun v hm => hno v (by simp [hm]))

/-- The Router Alert flags `seenAfter` sets, from a list with one Router Alert `ofNat 16 1`. -/
theorem seenAfter_alert_one_sets_rsvp : ∀ (opts : List Ipv6Option) (s : ipv6.Seen),
    (opts.filter (fun o => match o with | .routerAlert _ => true | _ => false)).length ≤ 1 →
    Ipv6Option.routerAlert (BitVec.ofNat 16 1) ∈ opts →
    (seenAfter s opts).rsvp = true ∧ (seenAfter s opts).alert = true := by
  intro opts
  induction opts with
  | nil => intro s _ hra; simp at hra
  | cons o rest ih =>
    intro s hc hra
    cases o with
    | routerAlert v =>
      have heq : ((Ipv6Option.routerAlert v :: rest).filter
          (fun o => match o with | .routerAlert _ => true | _ => false)).length =
          (rest.filter (fun o => match o with | .routerAlert _ => true | _ => false)).length + 1 := by
        simp
      have hnoRA : ∀ w, Ipv6Option.routerAlert w ∉ rest := fun w hm => by
        have hpos := List.length_pos_of_mem (List.mem_filter.mpr
          ⟨hm, by simp⟩ :
          Ipv6Option.routerAlert w ∈
            rest.filter (fun o => match o with | .routerAlert _ => true | _ => false))
        omega
      have hv : v = BitVec.ofNat 16 1 := by
        rcases List.mem_cons.mp hra with e | hr
        · exact (Ipv6Option.routerAlert.inj e).symm
        · exact absurd hr (hnoRA _)
      subst hv
      obtain ⟨h1, h2⟩ := seenAfter_no_alert_keeps rest
        { s with alert := true, rsvp := decide ((BitVec.ofNat 16 1).toNat = 1) } hnoRA
      simp only [seenAfter]
      exact ⟨h1.trans (by simp), h2⟩
    | pad1 =>
      have hc' : (rest.filter (fun o => match o with | .routerAlert _ => true | _ => false)).length ≤ 1 := by
        simpa [List.filter_cons] using hc
      have hr : Ipv6Option.routerAlert (BitVec.ofNat 16 1) ∈ rest := by
        rcases List.mem_cons.mp hra with e | hr
        · cases e
        · exact hr
      simp only [seenAfter]
      exact ih s hc' hr
    | padN d =>
      have hc' : (rest.filter (fun o => match o with | .routerAlert _ => true | _ => false)).length ≤ 1 := by
        simpa [List.filter_cons] using hc
      have hr : Ipv6Option.routerAlert (BitVec.ofNat 16 1) ∈ rest := by
        rcases List.mem_cons.mp hra with e | hr
        · cases e
        · exact hr
      simp only [seenAfter]
      exact ih s hc' hr
    | jumboPayload l =>
      have hc' : (rest.filter (fun o => match o with | .routerAlert _ => true | _ => false)).length ≤ 1 := by
        simpa [List.filter_cons] using hc
      have hr : Ipv6Option.routerAlert (BitVec.ofNat 16 1) ∈ rest := by
        rcases List.mem_cons.mp hra with e | hr
        · cases e
        · exact hr
      simp only [seenAfter]
      exact ih { s with jumbo := true } hc' hr
    | other t d =>
      have hc' : (rest.filter (fun o => match o with | .routerAlert _ => true | _ => false)).length ≤ 1 := by
        simpa [List.filter_cons] using hc
      have hr : Ipv6Option.routerAlert (BitVec.ofNat 16 1) ∈ rest := by
        rcases List.mem_cons.mp hra with e | hr
        · cases e
        · exact hr
      simp only [seenAfter]
      exact ih s hc' hr

/-- **One Router Alert `ofNat 16 1` in the options sets `rsvp` and `alert`.** -/
theorem seenAfter_rsvp_of (s : ipv6.Seen) (opts : List Ipv6Option)
    (hra : Ipv6Option.routerAlert (BitVec.ofNat 16 1) ∈ opts)
    (ha : (opts.filter (fun o => match o with | .routerAlert _ => true | _ => false)).length ≤ 1) :
    (seenAfter s opts).rsvp = true ∧ (seenAfter s opts).alert = true :=
  seenAfter_alert_one_sets_rsvp opts s ha hra

#print axioms seenAfter_rsvp_of

/-- `seenAfter` never clears a Jumbo Payload flag. -/
theorem seenAfter_jumbo_mono : ∀ (opts : List Ipv6Option) (s : ipv6.Seen),
    s.jumbo = true → (seenAfter s opts).jumbo = true := by
  intro opts
  induction opts with
  | nil => intro s h; simpa [seenAfter] using h
  | cons o rest ih =>
    intro s h
    cases o with
    | routerAlert v => simp only [seenAfter]; exact ih _ h
    | pad1 => simp only [seenAfter]; exact ih _ h
    | padN d => simp only [seenAfter]; exact ih _ h
    | jumboPayload l => simp only [seenAfter]; exact ih _ rfl
    | other t d => simp only [seenAfter]; exact ih _ h

theorem seenAfter_jumbo_of_all_seen : ∀ (opts : List Ipv6Option) (s : ipv6.Seen) (l : BitVec 32),
    Ipv6Option.jumboPayload l ∈ opts → (seenAfter s opts).jumbo = true := by
  intro opts
  induction opts with
  | nil => intro s l h; simp at h
  | cons o rest ih =>
    intro s l hl
    cases o with
    | jumboPayload l' =>
      simp only [seenAfter]
      exact seenAfter_jumbo_mono rest _ rfl
    | routerAlert v =>
      have hr : Ipv6Option.jumboPayload l ∈ rest := by
        rcases List.mem_cons.mp hl with e | hr
        · cases e
        · exact hr
      simp only [seenAfter]
      exact ih _ l hr
    | pad1 =>
      have hr : Ipv6Option.jumboPayload l ∈ rest := by
        rcases List.mem_cons.mp hl with e | hr
        · cases e
        · exact hr
      simp only [seenAfter]
      exact ih _ l hr
    | padN d =>
      have hr : Ipv6Option.jumboPayload l ∈ rest := by
        rcases List.mem_cons.mp hl with e | hr
        · cases e
        · exact hr
      simp only [seenAfter]
      exact ih _ l hr
    | other t d =>
      have hr : Ipv6Option.jumboPayload l ∈ rest := by
        rcases List.mem_cons.mp hl with e | hr
        · cases e
        · exact hr
      simp only [seenAfter]
      exact ih _ l hr

/-- **A Jumbo Payload option in the options sets the `jumbo` flag.** -/
theorem seenAfter_jumbo_of (s : ipv6.Seen) (opts : List Ipv6Option) (l : BitVec 32)
    (hl : Ipv6Option.jumboPayload l ∈ opts) : (seenAfter s opts).jumbo = true :=
  seenAfter_jumbo_of_all_seen opts s l hl

#print axioms seenAfter_jumbo_of

/-- Options with no Router Alert and no Jumbo Payload leave `seenAfter` the same. -/
theorem seenAfter_keeps_all_seen : ∀ (opts : List Ipv6Option) (s : ipv6.Seen),
    (∀ o ∈ opts, (∀ v, o ≠ .routerAlert v) ∧ (∀ l, o ≠ .jumboPayload l)) →
    seenAfter s opts = s := by
  intro opts
  induction opts with
  | nil => intro s _; simp [seenAfter]
  | cons o rest ih =>
    intro s hno
    have hra := (hno o (by simp)).1
    have hjb := (hno o (by simp)).2
    cases o with
    | routerAlert v => exact absurd rfl (hra v)
    | jumboPayload l => exact absurd rfl (hjb l)
    | pad1 =>
      simp only [seenAfter]
      exact ih s (fun o' ho' => hno o' (by simp [ho']))
    | padN d =>
      simp only [seenAfter]
      exact ih s (fun o' ho' => hno o' (by simp [ho']))
    | other t d =>
      simp only [seenAfter]
      exact ih s (fun o' ho' => hno o' (by simp [ho']))

/-- **Options with no Router Alert and no Jumbo Payload leave `seenAfter` unchanged.** -/
theorem seenAfter_keeps (s : ipv6.Seen) (opts : List Ipv6Option)
    (hno : ∀ o ∈ opts, (∀ v, o ≠ .routerAlert v) ∧ (∀ l, o ≠ .jumboPayload l)) :
    seenAfter s opts = s :=
  seenAfter_keeps_all_seen opts s hno

#print axioms seenAfter_keeps

/-! ## The extension-header chain -/

/-- **A chain with a Fragment header has a fragment answer, whatever follows it.** The
Fragment header's Next Header is the one the walk reads at `nh = 44`, which answers `true`. -/
theorem chainHasFragment_of_frag (body : Bytes) :
    ∀ (hs : List (ip.Extension × Bytes)) (nh : Nat), Linked nh hs → (∀ x ∈ hs, Shaped x.1 x.2) →
      (∃ x ∈ hs, kindOf x.1 = 44) → chainHasFragment nh (chainOctets hs ++ body) = true := by
  intro hs
  induction hs with
  | nil =>
    intro nh _ _ hex
    obtain ⟨x, hx, _⟩ := hex
    simp at hx
  | cons x xs ih =>
    obtain ⟨h, d⟩ := x
    intro nh hlink hshape hex
    obtain ⟨hk, hlink'⟩ := hlink
    have hsh : Shaped h d := hshape (h, d) (by simp)
    have hshape' : ∀ x ∈ xs, Shaped x.1 x.2 := fun x hx => hshape x (by simp [hx])
    by_cases h44 : kindOf h = 44
    · have hnh : nh = 44 := hk.symm.trans h44
      subst hnh
      rw [chainHasFragment.eq_def]
      simp [nhFragment_val]
    · have hex' : ∃ y ∈ xs, kindOf y.1 = 44 := by
        obtain ⟨y, hy, hy44⟩ := hex
        rcases List.mem_cons.mp hy with e | hy'
        · subst e
          exact absurd hy44 h44
        · exact ⟨y, hy', hy44⟩
      have hrec := ih (namesOf h) hlink' hshape' hex'
      have hA : chainOctets ((h, d) :: xs) ++ body =
          headerOctets h d ++ (chainOctets xs ++ body) := by
        simp [chainOctets, List.append_assoc]
      rw [hA]
      cases h with
      | HopByHop nh' sp =>
        simp only [kindOf] at hk
        subst hk
        obtain ⟨h8, hmax⟩ := hsh
        obtain ⟨l0, -, -, ld, lfit⟩ := options_layout nh'.val d (chainOctets xs ++ body)
          (by scalar_tac) h8 hmax
        rw [show headerOctets (.HopByHop nh' sp) d ++ (chainOctets xs ++ body) =
            [UInt8.ofNat nh'.val, UInt8.ofNat ((2 + d.length) / 8 - 1)] ++ d ++ (chainOctets xs ++ body)
            by simp [headerOctets]]
        rw [chf_skip 0 nh'.val _ _ (Or.inl rfl) l0 ld lfit]
        exact hrec
      | DestinationOptions nh' sp =>
        simp only [kindOf] at hk
        subst hk
        obtain ⟨h8, hmax⟩ := hsh
        obtain ⟨l0, -, -, ld, lfit⟩ := options_layout nh'.val d (chainOctets xs ++ body)
          (by scalar_tac) h8 hmax
        rw [show headerOctets (.DestinationOptions nh' sp) d ++ (chainOctets xs ++ body) =
            [UInt8.ofNat nh'.val, UInt8.ofNat ((2 + d.length) / 8 - 1)] ++ d ++ (chainOctets xs ++ body)
            by simp [headerOctets]]
        rw [chf_skip 60 nh'.val _ _ (Or.inr (Or.inr rfl)) l0 ld lfit]
        exact hrec
      | Routing nh' rt sl sp =>
        simp only [kindOf] at hk
        subst hk
        obtain ⟨h8, hmax⟩ := hsh
        obtain ⟨l0, -, -, -, -, ld, lfit⟩ := routing_layout nh'.val rt.val sl.val d
          (chainOctets xs ++ body) (by scalar_tac) (by scalar_tac) (by scalar_tac) h8 hmax
        rw [show headerOctets (.Routing nh' rt sl sp) d ++ (chainOctets xs ++ body) =
            [UInt8.ofNat nh'.val, UInt8.ofNat ((4 + d.length) / 8 - 1), UInt8.ofNat rt.val,
              UInt8.ofNat sl.val] ++ d ++ (chainOctets xs ++ body)
            by simp [headerOctets]]
        rw [chf_skip 43 nh'.val _ _ (Or.inr (Or.inl rfl)) l0 ld lfit]
        exact hrec
      | Fragment _ _ _ _ =>
        simp [kindOf] at h44
      | Authentication _ _ _ _ => exact (show False from hsh).elim

#print axioms chainHasFragment_of_frag

end Ipv6EncodeConverses
