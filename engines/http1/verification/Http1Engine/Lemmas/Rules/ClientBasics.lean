import FictionetEngineHttp1
import Http1Engine.Lemmas.LengthBody.Basics
import Http1Properties.ClientStep

/-! # What the client's events do to the log counts, and what the rule
state's methods do to the ring

The log side: how `outstandingMethods`, `sends` and `finals` grow by one
event. The Rust side: what `slot`, `insert`, `oldest`, `remove_oldest` and
`request_allowed` of `connection::Rules` did when they returned. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1 Http1Spec
open Http1EngineLengthBody (usub_ok uadd_ok)

namespace Http1EngineRules

set_option autoImplicit false

/-! ## The log -/

section Log

variable (log : List ClientEvent)

theorem om_send (m : Bytes) (c : Bool) :
    outstandingMethods (log ++ [.sendRequest m c]) = outstandingMethods log ++ [m] := by
  simp [outstandingMethods, List.foldl_append]

theorem om_interim (m : Bytes) (s : Nat) (v : Version) (fs : List Field) (t : Bool)
    (h : isInformational s = true) :
    outstandingMethods (log ++ [.recvResponse m s v fs t]) = outstandingMethods log := by
  simp [outstandingMethods, List.foldl_append, h]

theorem om_final (m : Bytes) (s : Nat) (v : Version) (fs : List Field) (t : Bool)
    (h : isInformational s = false) :
    outstandingMethods (log ++ [.recvResponse m s v fs t]) = (outstandingMethods log).drop 1 := by
  simp [outstandingMethods, List.foldl_append, h]

theorem om_unsolicited :
    outstandingMethods (log ++ [.recvUnsolicited]) = outstandingMethods log := by
  simp [outstandingMethods, List.foldl_append]

theorem sends_send (m : Bytes) (c : Bool) : sends (log ++ [.sendRequest m c]) = sends log + 1 := by
  simp [sends, List.filter_append]

theorem sends_recv (m : Bytes) (s : Nat) (v : Version) (fs : List Field) (t : Bool) :
    sends (log ++ [.recvResponse m s v fs t]) = sends log := by
  simp [sends, List.filter_append]

theorem sends_unsolicited : sends (log ++ [.recvUnsolicited]) = sends log := by
  simp [sends, List.filter_append]

theorem finals_send (m : Bytes) (c : Bool) : finals (log ++ [.sendRequest m c]) = finals log := by
  simp [finals, List.filter_append]

theorem finals_interim (m : Bytes) (s : Nat) (v : Version) (fs : List Field) (t : Bool)
    (h : isInformational s = true) : finals (log ++ [.recvResponse m s v fs t]) = finals log := by
  simp [finals, List.filter_append, h]

theorem finals_final (m : Bytes) (s : Nat) (v : Version) (fs : List Field) (t : Bool)
    (h : isInformational s = false) :
    finals (log ++ [.recvResponse m s v fs t]) = finals log + 1 := by
  simp [finals, List.filter_append, h]

theorem finals_unsolicited : finals (log ++ [.recvUnsolicited]) = finals log := by
  simp [finals, List.filter_append]

theorem finals_close : finals (log ++ [.close]) = finals log := by
  simp [finals, List.filter_append]

theorem finals_le (e : ClientEvent) : finals log ≤ finals (log ++ [e]) := by
  simp only [finals, List.filter_append, List.length_append]
  omega

end Log

/-- An informational status is not a successful one. -/
theorem not_successful_of_informational {s : Nat} (h : isInformational s = true) :
    isSuccessful s = false := by
  simp only [isInformational, isSuccessful, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

theorem informational_101 : isInformational 101 = true := by decide

/-! ## The ring -/

theorem client_mod_two {a n : Nat} (h : a < 2 * n) : a % n = if a < n then a else a - n := by
  split
  · exact Nat.mod_eq_of_lt (by assumption)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem client_u64_size : U64.size = 2 ^ 64 := by
  simp [U64.size_def, U64.numBits]

variable {P : Usize}

/-- `slot`: the row `off` places after `start`, around the ring. -/
theorem slot_val {r : connection.Rules P} {off at_ : Usize} (hs : r.start.val < P.val)
    (ho : off.val ≤ P.val) (h : connection.Rules.slot r off = ok at_) :
    at_.val = (r.start.val + off.val) % P.val := by
  unfold connection.Rules.slot at h
  ok_simp h
  obtain ⟨a, ha, h⟩ := h
  have hav := uadd_ok ha
  rw [client_mod_two (by omega)]
  split at h
  · rename_i hlt
    have := (UScalar.lt_equiv _ _).mp hlt
    simp only [Result.ok.injEq] at h
    subst h
    split <;> omega
  · rename_i hlt
    have := (UScalar.lt_equiv _ _).not.mp hlt
    have := usub_ok h
    split <;> omega

/-- What `insert` did to the ring when it recorded a request. -/
structure client_Inserted (r r' : connection.Rules P) (info : connection.Info) : Prop where
  rows : r'.rows.val = r.rows.val.set ((r.start.val + r.pending.val) % P.val) info
  start : r'.start = r.start
  pending : r'.pending.val = r.pending.val + 1
  first : r'.first = r.first
  next : r'.next_number.val = (r.next_number.val + 1) % 2 ^ 64
  unrep : r'.unrepeatable.val = r.unrepeatable.val + (if info.traits.idempotent then 0 else 1)
  stop : r'.stop_requests = r.stop_requests
  gate : r'.recovery_gate = r.recovery_gate

theorem client_insert_ok {r : connection.Rules P} {info : connection.Info}
    {p : Option U64 × connection.Rules P} (hs : r.start.val < P.val) (hp : r.pending.val < P.val)
    (h : connection.Rules.insert r info = ok p) : p.1 = some r.next_number ∧ client_Inserted r p.2 info := by
  unfold connection.Rules.insert at h
  have hnge : ¬ (r.pending ≥ P) := fun hge => by
    have := (UScalar.le_equiv _ _).mp hge; omega
  simp only [hnge, ↓reduceIte] at h
  ok_simp h
  obtain ⟨at_, hat, h⟩ := h
  have hatv := slot_val hs (by omega) hat
  have hatlt : at_.val < P.val := by rw [hatv]; exact Nat.mod_lt _ (by omega)
  have hnge2 : ¬ (at_ ≥ P) := fun hge => by
    have := (UScalar.le_equiv _ _).mp hge; omega
  simp only [hnge2, ↓reduceIte] at h
  ok_simp h
  obtain ⟨x, back, hidx, i, hi, i1, hi1, i2, hi2, h⟩ := h
  have hiv := uadd_ok hi
  simp only [lift, Result.ok.injEq] at hi1
  subst hi1
  have hback : back = Aeneas.Std.Array.set r.rows at_ := by
    unfold Array.index_mut_usize at hidx
    ok_simp hidx
    obtain ⟨a, -, hab⟩ := hidx
    simp only [Prod.mk.injEq] at hab
    exact hab.2.symm
  have hunrep : i2.val = r.unrepeatable.val + (if info.traits.idempotent then 0 else 1) := by
    split at hi2
    · rename_i hid
      simp only [Result.ok.injEq] at hi2
      subst hi2
      simp [hid]
    · rename_i hid
      have := uadd_ok hi2
      simp only [Bool.not_eq_true] at hid
      simp [hid, this]
  have hrows : (back info).val = r.rows.val.set ((r.start.val + r.pending.val) % P.val) info := by
    simp only [hback, Aeneas.Std.Array.set_val_eq, hatv]
  have hpend : i.val = r.pending.val + 1 := by simp [hiv]
  split at h
  · ok_simp h
    obtain ⟨e, -, h⟩ := h
    subst h
    exact ⟨rfl, hrows, rfl, hpend, rfl, by simp [client_u64_size], hunrep, rfl, rfl⟩
  · simp only [Result.ok.injEq] at h
    subst h
    exact ⟨rfl, hrows, rfl, hpend, rfl, by simp [client_u64_size], hunrep, rfl, rfl⟩

/-- `oldest`: the row at `start` when a request is pending. -/
theorem client_oldest_ok {r : connection.Rules P} {o : Option connection.Info} (hs : r.start.val < P.val)
    (hp : 0 < r.pending.val) (h : connection.Rules.oldest r = ok o) :
    ∃ x, r.rows.val[r.start.val]? = some x ∧ o = some x := by
  unfold connection.Rules.oldest at h
  have h0 : ¬ (r.pending = 0#usize) := by
    intro e; rw [e] at hp; simp at hp
  have h1 : ¬ (r.start ≥ P) := fun hge => by
    have := (UScalar.le_equiv _ _).mp hge; omega
  simp only [h0, h1, ↓reduceIte] at h
  ok_simp h
  obtain ⟨x, hx, rfl⟩ := h
  refine ⟨x, ?_, rfl⟩
  unfold Aeneas.Std.Array.index_usize at hx
  split at hx
  · simp at hx
  · rename_i y hy
    simp only [Result.ok.injEq] at hx
    subst hx
    simpa using hy

/-- What `remove_oldest` did to the ring when a request was pending. -/
structure client_Removed (r r' : connection.Rules P) : Prop where
  rows : r'.rows = r.rows
  start : r'.start.val = (r.start.val + 1) % P.val
  pending : r'.pending.val = r.pending.val - 1
  first : r'.first.val = (r.first.val + 1) % 2 ^ 64
  next : r'.next_number = r.next_number
  unrep : ∃ x, r.rows.val[r.start.val]? = some x ∧ r'.unrepeatable.val =
    if x.traits.idempotent = false ∧ r.unrepeatable.val ≠ 0 then r.unrepeatable.val - 1
    else r.unrepeatable.val
  stop : r'.stop_requests = r.stop_requests
  gate : r'.recovery_gate = r.recovery_gate

theorem client_remove_oldest_ok {r r' : connection.Rules P} (hs : r.start.val < P.val)
    (hp : 0 < r.pending.val) (h : connection.Rules.remove_oldest r = ok r') : client_Removed r r' := by
  unfold connection.Rules.remove_oldest at h
  ok_simp h
  obtain ⟨o, ho, h⟩ := h
  obtain ⟨x, hx, rfl⟩ := client_oldest_ok hs hp ho
  simp only at h
  ok_simp h
  obtain ⟨e, he, u, hu, st, hst, pd, hpd, f, hf, h⟩ := h
  subst h
  simp only [lift, Result.ok.injEq] at hf
  subst hf
  have hstv := slot_val (r := { r with errors := e, unrepeatable := u }) hs (by simp; omega) hst
  have hpdv := usub_ok hpd
  refine ⟨rfl, by simpa using hstv, by simpa using hpdv.2, by simp [client_u64_size], rfl, ⟨x, hx, ?_⟩,
    rfl, rfl⟩
  split at hu
  · rename_i hc
    have := usub_ok hu
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hc
    have hc2 : r.unrepeatable.val ≠ 0 := fun h0 => hc.2 (UScalar.eq_of_val_eq (by simpa using h0))
    simp only [Bool.not_eq_true] at hc
    simp only [hc.1, ne_eq, hc2, not_false_eq_true, and_self, ↓reduceIte]
    simpa using this.2
  · rename_i hc
    simp only [Result.ok.injEq] at hu
    subst hu
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, not_and, Decidable.not_not] at hc
    split
    · rename_i h2
      exfalso
      have := hc (by simpa using h2.1)
      exact h2.2 (by simp [this])
    · rfl

/-- `request_allowed` said yes. -/
theorem request_allowed_true {r : connection.Rules P}
    (h : connection.Rules.request_allowed r = ok true) :
    r.stop_requests = false ∧ (r.recovery_gate = false ∨ r.pending.val = 0) ∧
      r.unrepeatable.val = 0 ∧ r.pending.val < P.val := by
  unfold connection.Rules.request_allowed at h
  split at h
  · simp at h
  · rename_i hstop
    split at h
    · simp at h
    · rename_i hg
      split at h
      · simp at h
      · rename_i hu
        simp only [Result.ok.injEq, decide_eq_true_eq] at h
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, not_and, Decidable.not_not,
          Bool.not_eq_true] at hstop hg hu
        refine ⟨hstop, ?_, by simp [hu], (UScalar.lt_equiv _ _).mp h⟩
        cases hgate : r.recovery_gate
        · exact Or.inl rfl
        · exact Or.inr (by simp [hg hgate])

/-- `send_request`: the request goes in its row; "close" stops requests. -/
theorem send_request_ok {r : connection.Rules P} {info : connection.Info}
    {p : Option U64 × connection.Rules P} (hs : r.start.val < P.val) (hp : r.pending.val < P.val)
    (h : connection.Rules.send_request r info = ok p) :
    p.1 = some r.next_number ∧ ∃ r1, client_Inserted r r1 info ∧ p.2 = { r1 with stop_requests := info.close } := by
  unfold connection.Rules.send_request at h
  ok_simp h
  obtain ⟨o, r1, hins, h⟩ := h
  obtain ⟨ho, hI⟩ := client_insert_ok hs hp hins
  simp only at ho
  subst ho
  simp only [Result.ok.injEq] at h
  subst h
  exact ⟨rfl, r1, hI, rfl⟩

/-- `request_sent` marks one row's content sent, or does nothing. -/
theorem request_sent_ok {r r' : connection.Rules P} {n : U64}
    (h : connection.Rules.request_sent r n = ok r') :
    r' = r ∨ ∃ (j : Usize) (x : connection.Info), r.rows.val[j.val]? = some x ∧
      r' = { r with rows := Aeneas.Std.Array.set r.rows j { x with received := true } } := by
  unfold connection.Rules.request_sent at h
  ok_simp h
  obtain ⟨j, -, h⟩ := h
  split at h
  · ok_simp h
    obtain ⟨x, back, hidx, h⟩ := h
    unfold Aeneas.Std.Array.index_mut_usize at hidx
    ok_simp hidx
    obtain ⟨y, hy, hyb⟩ := hidx
    simp only [Prod.mk.injEq] at hyb
    obtain ⟨rfl, rfl⟩ := hyb
    unfold Aeneas.Std.Array.index_usize at hy
    split at hy
    · simp at hy
    · rename_i z hz
      simp only [Result.ok.injEq] at hy
      subst hy
      subst h
      exact Or.inr ⟨j, z, by simpa using hz, rfl⟩
  · simp only [Result.ok.injEq] at h
    exact Or.inl h.symm

end Http1EngineRules
