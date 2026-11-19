import Http2EngineView

/-! # The queued transmissions and the wire's field storage

Lemmas about `transmissionsOf` (`Http2EngineView`): each queued HEADERS
takes its field list from the front of the wire's field storage, in queue
order. Appending to the queue, keeping a prefix of it, and counting its
octets, all against the spec's `Interface.Transmission` values. Nothing here
reads the translation's functions, only its types.
-/

open Aeneas Aeneas.Std Result
open Http2EngineView
open Http2Spec Http2Spec.Interface

namespace Http2EngineWire

abbrev Tr (B : Type _) := fictionet_engine_http2.Transmission B
abbrev FL := fictionet_engine_http2.FieldLengths

/-! ## Field lists -/

theorem fieldOctets_append (xs ys : List FL) :
    fieldOctets (xs ++ ys) = fieldOctets xs + fieldOctets ys := by
  simp [fieldOctets]

/-- A field list reads only the octets its lengths cover. -/
theorem fieldsOf_append : ∀ (fl : List FL) (os os' : List U8), fieldOctets fl ≤ os.length →
    fieldsOf fl (os ++ os') = fieldsOf fl os
  | [], _, _, _ => rfl
  | f :: fl, os, os', h => by
    simp only [fieldOctets, List.map_cons, List.sum_cons] at h
    have hr := fieldsOf_append fl (os.drop (f.name.val + f.value.val)) os'
      (by simp only [fieldOctets, List.length_drop] at h ⊢; omega)
    simp only [fieldsOf]
    rw [List.drop_append_of_le_length (show f.name.val + f.value.val ≤ os.length by omega), hr,
      List.take_append_of_le_length (show f.name.val ≤ os.length by omega),
      List.drop_append_of_le_length (show f.name.val ≤ os.length by omega),
      List.take_append_of_le_length (by simp; omega)]

theorem fieldsOf_take (fl : List FL) (os : List U8) (m : Nat) (h : fieldOctets fl ≤ m) :
    fieldsOf fl (os.take m) = fieldsOf fl os := by
  by_cases hm : m ≤ os.length
  · conv_rhs => rw [← List.take_append_drop m os]
    exact (fieldsOf_append fl _ _ (by simp; omega)).symm
  · rw [List.take_of_length_le (by omega)]

/-- The octet count of a field list that is all there (`fieldBytes`). -/
theorem fieldBytes_fieldsOf (fl : List FL) :
    ∀ os : List U8, fieldOctets fl ≤ os.length →
      fieldBytes (fieldsOf fl os) = fieldOctets fl + 32 * fl.length := by
  induction fl with
  | nil => intro _ _; simp [fieldsOf, fieldBytes, fieldOctets]
  | cons f fl ih =>
    intro os hos
    simp only [fieldOctets, List.map_cons, List.sum_cons] at hos
    have := ih (os.drop (f.name.val + f.value.val))
      (by simp only [fieldOctets, List.length_drop] at hos ⊢; omega)
    simp only [fieldBytes, fieldOctets, fieldsOf, List.map_cons, List.sum_cons, List.length_map,
      List.length_take, List.length_drop, List.length_cons] at this ⊢
    rw [this]
    have h1 : min f.name.val os.length = f.name.val := by omega
    have h2 : min f.value.val (os.length - f.name.val) = f.value.val := by omega
    rw [h1, h2]; ring

/-! ## What the queue carries -/

theorem wireCarried_nil : wireCarried ([] : List (Tr B)) = (0, 0) := rfl

theorem wireCarried_cons (w : Tr B) (ws : List (Tr B)) :
    wireCarried (w :: ws) =
      ((carriedW w).1 + (wireCarried ws).1, (carriedW w).2 + (wireCarried ws).2) := by
  simp [wireCarried]

theorem wireCarried_append (ws ys : List (Tr B)) :
    wireCarried (ws ++ ys) =
      ((wireCarried ws).1 + (wireCarried ys).1, (wireCarried ws).2 + (wireCarried ys).2) := by
  simp [wireCarried]

/-- An agreeing HEADERS carries its fields' octets. -/
theorem carried_octets (bytes : B → List UInt8) (fs : List FL) (w : Tr B)
    (hl : lengthsAgree bytes fs w) :
    (carriedW w).1 = fieldOctets (fs.take (carriedW w).2) := by
  cases w with
  | Headers _ _ n b =>
    simp only [lengthsAgree] at hl
    simp only [carriedW]; omega
  | _ => simp [carriedW, fieldOctets]

theorem length_transmissionsOf (bytes : B → List UInt8) (r : fictionet_engine_http2.Role) :
    ∀ (ws : List (Tr B)) (os : List U8) (fs : List FL),
      (transmissionsOf bytes r ws os fs).length = ws.length
  | [], _, _ => rfl
  | w :: ws, os, fs => by
    simp [transmissionsOf, length_transmissionsOf bytes r ws]

theorem isEmpty_transmissionsOf (bytes : B → List UInt8) (r : fictionet_engine_http2.Role)
    (ws : List (Tr B)) (os : List U8) (fs : List FL) :
    (transmissionsOf bytes r ws os fs).isEmpty = ws.isEmpty := by
  cases ws <;> rfl

/-- A transmission reads only the field storage it carries. -/
theorem transmission_append (bytes : B → List UInt8) (r : fictionet_engine_http2.Role) (w : Tr B)
    (os os' : List U8) (fs fs' : List FL) (hl : lengthsAgree bytes fs w)
    (ho : (carriedW w).1 ≤ os.length) :
    Http2EngineView.transmission bytes r (os ++ os') (fs ++ fs') w = Http2EngineView.transmission bytes r os fs w := by
  cases w with
  | Headers id last n b =>
    simp only [lengthsAgree] at hl
    simp only [carriedW] at ho
    simp only [Http2EngineView.transmission]
    rw [List.take_append_of_le_length hl.1, fieldsOf_append _ _ _ (by omega)]
  | _ => rfl

/-- Appending to the queue, with what the appended transmissions carry
after the storage the queue's own carry. -/
theorem transmissionsOf_append (bytes : B → List UInt8) (r : fictionet_engine_http2.Role)
    (ys : List (Tr B)) (os' : List U8) (fs' : List FL) :
    ∀ (ws : List (Tr B)) (os : List U8) (fs : List FL), WireAgrees bytes ws fs →
      wireCarried ws = (os.length, fs.length) →
      transmissionsOf bytes r (ws ++ ys) (os ++ os') (fs ++ fs') =
        transmissionsOf bytes r ws os fs ++ transmissionsOf bytes r ys os' fs'
  | [], os, fs, _, hc => by
    rw [wireCarried_nil] at hc
    simp only [Prod.mk.injEq] at hc
    obtain ⟨h1, h2⟩ := hc
    rw [List.eq_nil_of_length_eq_zero h1.symm, List.eq_nil_of_length_eq_zero h2.symm]
    rfl
  | w :: ws, os, fs, ha, hc => by
    obtain ⟨hl, ha'⟩ := ha
    rw [wireCarried_cons] at hc
    simp only [Prod.mk.injEq] at hc
    obtain ⟨h1, h2⟩ := hc
    have ih := transmissionsOf_append bytes r ys os' fs' ws (os.drop (carriedW w).1)
      (fs.drop (carriedW w).2) ha'
      (Prod.ext (by simp only [List.length_drop]; omega) (by simp only [List.length_drop]; omega))
    simp only [List.cons_append, transmissionsOf]
    rw [transmission_append bytes r w os os' fs fs' hl (by omega),
      List.drop_append_of_le_length (show (carriedW w).1 ≤ os.length by omega),
      List.drop_append_of_le_length (show (carriedW w).2 ≤ fs.length by omega), ih]

/-- The agreement of an appended queue. -/
theorem wireAgrees_append (bytes : B → List UInt8) (ys : List (Tr B)) (fs' : List FL)
    (hy : WireAgrees bytes ys fs') :
    ∀ (ws : List (Tr B)) (fs : List FL), WireAgrees bytes ws fs →
      (wireCarried ws).2 = fs.length → WireAgrees bytes (ws ++ ys) (fs ++ fs')
  | [], fs, _, hc => by
    rw [wireCarried_nil] at hc
    rw [List.eq_nil_of_length_eq_zero hc.symm]; exact hy
  | w :: ws, fs, ha, hc => by
    obtain ⟨hl, ha'⟩ := ha
    rw [wireCarried_cons] at hc
    simp only at hc
    have ih := wireAgrees_append bytes ys fs' hy ws (fs.drop (carriedW w).2) ha' (by simp; omega)
    refine ⟨?_, ?_⟩
    · cases w with
      | Headers _ _ n b =>
        simp only [lengthsAgree] at hl ⊢
        simp only [carriedW] at hc
        refine ⟨by simp; omega, ?_⟩
        rw [List.take_append_of_le_length hl.1]; exact hl.2
      | _ => exact hl
    · rw [List.drop_append_of_le_length (by omega)]; exact ih

/-- A transmission that keeps no field list, appended at the back. -/
theorem transmissionsOf_snoc (bytes : B → List UInt8) (r : fictionet_engine_http2.Role)
    (ws : List (Tr B)) (os : List U8) (fs : List FL) (t : Tr B)
    (ha : WireAgrees bytes ws fs) (hc : wireCarried ws = (os.length, fs.length)) :
    transmissionsOf bytes r (ws ++ [t]) os fs =
      transmissionsOf bytes r ws os fs ++ [Http2EngineView.transmission bytes r [] [] t] := by
  have := transmissionsOf_append bytes r [t] [] [] ws os fs ha hc
  simpa [transmissionsOf] using this

/-! ## Keeping a prefix -/

theorem wireCarried_le_take (ws : List (Tr B)) (k : Nat) :
    (wireCarried (ws.take k)).1 ≤ (wireCarried ws).1 ∧
      (wireCarried (ws.take k)).2 ≤ (wireCarried ws).2 := by
  have e := wireCarried_append (ws.take k) (ws.drop k)
  rw [List.take_append_drop] at e
  rw [e]; simp

/-- The first `k` queued transmissions and the storage they carry. -/
theorem transmissionsOf_take (bytes : B → List UInt8) (r : fictionet_engine_http2.Role) :
    ∀ (k : Nat) (ws : List (Tr B)) (os : List U8) (fs : List FL), WireAgrees bytes ws fs →
      (wireCarried ws).1 ≤ os.length → (wireCarried ws).2 ≤ fs.length →
      transmissionsOf bytes r (ws.take k) (os.take (wireCarried (ws.take k)).1)
          (fs.take (wireCarried (ws.take k)).2) =
        (transmissionsOf bytes r ws os fs).take k ∧
      WireAgrees bytes (ws.take k) (fs.take (wireCarried (ws.take k)).2)
  | 0, ws, os, fs, _, _, _ => by simp [transmissionsOf, WireAgrees]
  | _ + 1, [], os, fs, _, _, _ => by simp [transmissionsOf, WireAgrees]
  | k + 1, w :: ws, os, fs, ha, ho, hf => by
    obtain ⟨hl, ha'⟩ := ha
    rw [wireCarried_cons] at ho hf
    simp only at ho hf
    obtain ⟨ih1, ih2⟩ := transmissionsOf_take bytes r k ws (os.drop (carriedW w).1)
      (fs.drop (carriedW w).2) ha' (by simp; omega) (by simp; omega)
    have hle := wireCarried_le_take ws k
    simp only [List.take_succ_cons, wireCarried_cons, transmissionsOf, WireAgrees,
      List.drop_take]
    have e1 : (carriedW w).1 + (wireCarried (List.take k ws)).1 - (carriedW w).1 =
        (wireCarried (List.take k ws)).1 := by omega
    have e2 : (carriedW w).2 + (wireCarried (List.take k ws)).2 - (carriedW w).2 =
        (wireCarried (List.take k ws)).2 := by omega
    rw [e1, e2, ih1]
    refine ⟨?_, ?_, ih2⟩
    · congr 1
      conv_rhs => rw [← List.take_append_drop ((carriedW w).1 + (wireCarried (ws.take k)).1) os,
        ← List.take_append_drop ((carriedW w).2 + (wireCarried (ws.take k)).2) fs]
      refine (transmission_append bytes r w _ _ _ _ ?_ (by simp; omega)).symm
      cases w with
      | Headers _ _ n b =>
        simp only [lengthsAgree] at hl ⊢
        simp only [carriedW] at ho hf ⊢
        refine ⟨by simp; omega, ?_⟩
        rw [List.take_take, Nat.min_eq_left (by omega)]; exact hl.2
      | _ => exact hl
    · cases w with
      | Headers _ _ n b =>
        simp only [lengthsAgree] at hl ⊢
        simp only [carriedW] at ho hf ⊢
        refine ⟨by simp; omega, ?_⟩
        rw [List.take_take, Nat.min_eq_left (by omega)]; exact hl.2
      | _ => exact hl

/-- Each transmission of an agreeing queue agrees against some field list. -/
theorem agrees_mem (bytes : B → List UInt8) :
    ∀ (ws : List (Tr B)) (fs : List FL), WireAgrees bytes ws fs →
      ∀ w ∈ ws, ∃ fs', lengthsAgree bytes fs' w
  | [], _, _, _, hw => by cases hw
  | v :: ws, fs, ha, w, hw => by
    obtain ⟨hl, ha'⟩ := ha
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨fs, hl⟩
    · exact agrees_mem bytes ws _ ha' w hw

/-! ## Octet counts -/

/-- The engine's count of a transmission's octets (`Transmission::bytes`):
a HEADERS keeps its own, every other transmission is what it stands for. -/
def bytesOf (bytes : B → List UInt8) (r : fictionet_engine_http2.Role) : Tr B → Nat
  | .Headers _ _ _ b => b.val
  | t => transmissionBytes (Http2EngineView.transmission bytes r [] [] t)

/-- The spec octets of the engine's queued transmissions, as the engine
counts them. -/
def wireOctets (bytes : B → List UInt8) (r : fictionet_engine_http2.Role) (ws : List (Tr B)) :
    Nat :=
  (ws.map (bytesOf bytes r)).sum

theorem transmissionBytes_eq (bytes : B → List UInt8) (r : fictionet_engine_http2.Role)
    (w : Tr B) (os : List U8) (fs : List FL) (hl : lengthsAgree bytes fs w)
    (ho : (carriedW w).1 ≤ os.length) :
    transmissionBytes (Http2EngineView.transmission bytes r os fs w) = bytesOf bytes r w := by
  cases w with
  | Headers id last n b =>
    simp only [lengthsAgree] at hl
    simp only [carriedW] at ho
    simp only [Http2EngineView.transmission, transmissionBytes, bytesOf]
    rw [fieldBytes_fieldsOf _ _ (by omega), List.length_take, Nat.min_eq_left hl.1]
    omega
  | _ => rfl

/-- The queue's octets, as the spec counts them, are the engine's count. -/
theorem wire_bytes (bytes : B → List UInt8) (r : fictionet_engine_http2.Role) :
    ∀ (ws : List (Tr B)) (os : List U8) (fs : List FL), WireAgrees bytes ws fs →
      (wireCarried ws).1 ≤ os.length →
      ((transmissionsOf bytes r ws os fs).map transmissionBytes).sum = wireOctets bytes r ws
  | [], _, _, _, _ => rfl
  | w :: ws, os, fs, ha, ho => by
    obtain ⟨hl, ha'⟩ := ha
    rw [wireCarried_cons] at ho
    simp only at ho
    have ih := wire_bytes bytes r ws (os.drop (carriedW w).1) (fs.drop (carriedW w).2) ha'
      (by simp; omega)
    simp only [transmissionsOf, List.map_cons, List.sum_cons, wireOctets] at ih ⊢
    rw [ih, transmissionBytes_eq bytes r w os fs hl (by omega)]

theorem wireOctets_append (bytes : B → List UInt8) (r : fictionet_engine_http2.Role)
    (ws ys : List (Tr B)) :
    wireOctets bytes r (ws ++ ys) = wireOctets bytes r ws + wireOctets bytes r ys := by
  simp [wireOctets]

/-- An agreeing HEADERS's count covers what it carries, 32 per field. -/
theorem carried_le_bytes (bytes : B → List UInt8) (r : fictionet_engine_http2.Role) (fs : List FL)
    (w : Tr B) (hl : lengthsAgree bytes fs w) :
    (carriedW w).1 + 32 * (carriedW w).2 = bytesOf bytes r w ∨ carriedW w = (0, 0) := by
  cases w with
  | Headers _ _ n b =>
    simp only [lengthsAgree] at hl
    left; simp only [carriedW, bytesOf]; omega
  | _ => right; rfl

/-- What the queue carries is within its octet count. -/
theorem carried_le_wireOctets (bytes : B → List UInt8) (r : fictionet_engine_http2.Role) :
    ∀ (ws : List (Tr B)) (fs : List FL), WireAgrees bytes ws fs →
      (wireCarried ws).1 + 32 * (wireCarried ws).2 ≤ wireOctets bytes r ws
  | [], _, _ => by simp [wireCarried, wireOctets]
  | w :: ws, fs, ha => by
    obtain ⟨hl, ha'⟩ := ha
    have ih := carried_le_wireOctets bytes r ws _ ha'
    rw [wireCarried_cons]
    simp only [wireOctets, List.map_cons, List.sum_cons] at ih ⊢
    rcases carried_le_bytes bytes r fs w hl with e | e
    · omega
    · rw [e]; simp only; omega

end Http2EngineWire
