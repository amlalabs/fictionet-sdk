import DhcpEngine.Lemmas.Client.Stage

/-! # A call of the DHCP client cut into its stages

Per-function `*_spec` lemmas for the entry points of `Client.step`
(`engines/dhcp/src/lib.rs`): `Client.fire` answers false only with the
client unchanged and true only with a timer due (`fire_false_spec`,
`fire_true_spec`); the pump's loop runs the rounds `Pumped` names
(`pump_loop_spec`, `pump_spec`); and each kind of call either does nothing
(`Untaken`) or runs its own stage, with the checks it passed, then the pump
(`CallSpec`, `step_spec`). `CallSpec` implies `StagesOf`
(`callSpec_stagesOf`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)

namespace DhcpClientView

/-- A `bind` that answers `ok` ran its first part to `ok`. -/
theorem bind_eq_ok {α β : Type} (x : Result α) (f : α → Result β) (y : β)
    (h : Std.bind x f = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  induction x using Result.cases with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

/-- A part whose result is answered as `(true, _)` never answers `(false, _)`. -/
theorem bind_true_ne {α : Type} (x : Result α) (c₁ : α) :
    Std.bind x (fun s => ok (true, s)) ≠ ok (false, c₁) := by
  intro h
  obtain ⟨a, -, h⟩ := bind_eq_ok _ _ _ h
  simp [Result.ok.injEq] at h

section Call

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- Writing back the lease `Client.fire` read changes nothing. -/
theorem with_lease_self (c : Client B M V D W S OFFERS OUT) (o : Option (Lease B))
    (h : o = c.lease) : { c with lease := o } = c := by
  subst h; rfl

/-- `Client.fire_ordinary` answers false only with the client unchanged. -/
theorem fire_ordinary_false_spec (entropy : E) (c c₁ : Client B M V D W S OFFERS OUT)
    (t : Timer)
    (h : Client.fire_ordinary asRef cl inst EInst c entropy t = ok (false, c₁)) : c₁ = c := by
  unfold Client.fire_ordinary at h
  obtain ⟨b, -, h⟩ := bind_eq_ok _ _ _ h
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h
    exact h.2.symm
  | true =>
    rw [ite_eq_left_of_eq_true _ _ (eq_self true)] at h
    cases t with
    | Choose =>
      obtain ⟨row, -, h⟩ := bind_eq_ok _ _ _ h
      split at h
      · exact absurd h (bind_true_ne _ _)
      · simp [Result.ok.injEq] at h
    | _ => exact absurd h (bind_true_ne _ _)

/-- `Client.fire` answers false only with the client unchanged. -/
theorem fire_false_spec (entropy : E) (c c₁ : Client B M V D W S OFFERS OUT)
    (h : Client.fire asRef cl inst EInst c entropy = ok (false, c₁)) : c₁ = c := by
  unfold Client.fire at h
  obtain ⟨o, -, h⟩ := bind_eq_ok _ _ _ h
  cases o with
  | none => simp only [Result.ok.injEq, Prod.mk.injEq] at h; exact h.2.symm
  | some t =>
    obtain ⟨⟨o1, address⟩, hl, h⟩ := bind_eq_ok _ _ _ h
    rw [uncurry_apply_pair] at h
    have ho1 : o1 = c.lease := by
      cases hc : c.lease <;> rw [hc] at hl <;> simp only [Result.ok.injEq, Prod.mk.injEq] at hl <;>
        exact hl.1.symm
    rw [with_lease_self c o1 ho1] at h
    cases t with
    | Expire => exact absurd h (bind_true_ne _ _)
    | CandidateExpire => exact absurd h (bind_true_ne _ _)
    | Rebind => exact absurd h (bind_true_ne _ _)
    | Renew => exact absurd h (bind_true_ne _ _)
    | Choose => exact fire_ordinary_false_spec asRef cl inst EInst entropy c c₁ _ h
    | Start => exact fire_ordinary_false_spec asRef cl inst EInst entropy c c₁ _ h
    | Retry => exact fire_ordinary_false_spec asRef cl inst EInst entropy c c₁ _ h
    | GiveUp => exact fire_ordinary_false_spec asRef cl inst EInst entropy c c₁ _ h

/-- `Client.fire` answers true only when a timer is due. -/
theorem fire_true_spec (entropy : E) (c c₁ : Client B M V D W S OFFERS OUT)
    (h : Client.fire asRef cl inst EInst c entropy = ok (true, c₁)) :
    ∃ t, Client.timer asRef cl inst c = ok (some t) := by
  unfold Client.fire at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok _ _ _ h
  cases o with
  | none => simp [Result.ok.injEq] at h
  | some t => exact ⟨t, ho⟩

/-- The pump's loop with nothing left to run. -/
theorem pump_loop_zero (entropy : E) (c : Client B M V D W S OFFERS OUT) :
    Client.pump_loop asRef cl inst EInst c entropy 0#u8 = ok c := by
  unfold Client.pump_loop
  have h0 : ¬ ((0#u8 : U8) > 0#u8) := by decide
  simp only [h0, ↓reduceIte]

/-- The pump's loop with `k` rounds left runs the rounds `Pumped` names. -/
theorem pump_loop_spec (entropy : E) :
    ∀ (k : Nat) (r : U8) (c c' : Client B M V D W S OFFERS OUT), r.val = k →
      Client.pump_loop asRef cl inst EInst c entropy r = ok c' →
      ∃ rest, Pumped asRef cl inst EInst entropy k c c' rest
  | 0, r, c, c', hr, h => by
    have hr0 : r = 0#u8 := UScalar.eq_of_val_eq (by rw [hr]; rfl)
    rw [hr0, pump_loop_zero] at h
    rw [Result.ok.injEq] at h; subst h
    exact ⟨[], .spent c⟩
  | k + 1, r, c, c', hr, h => by
    unfold Client.pump_loop at h
    have hgt : r > 0#u8 := (UScalar.lt_equiv _ _).2 (by rw [hr]; simp)
    simp only [hgt, ↓reduceIte] at h
    obtain ⟨⟨b, c₁⟩, hf, h⟩ := bind_eq_ok _ _ _ h
    rw [uncurry_apply_pair] at h
    cases b with
    | true =>
      rw [ite_eq_left_of_eq_true _ _ (eq_self true)] at h
      obtain ⟨r1, hr1, h⟩ := bind_eq_ok _ _ _ h
      obtain ⟨z, hz, hzv⟩ := Library.ok_of_spec (U8.sub_spec (x := r) (y := 1#u8) (by scalar_tac))
      rw [hz, Result.ok.injEq] at hr1
      rw [← hr1] at h
      obtain ⟨rest, hp⟩ := pump_loop_spec entropy k z c₁ c' (by simp at hzv; omega) h
      obtain ⟨t, ht⟩ := fire_true_spec asRef cl inst EInst entropy c c₁ hf
      exact ⟨_, .fired k c c₁ c' rest t ht hf hp⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hc₁ := fire_false_spec asRef cl inst EInst entropy c c₁ hf
      rw [hc₁] at hf h
      rw [pump_loop_zero, Result.ok.injEq] at h
      rw [← h]
      exact ⟨[], .idle k c hf⟩

/-- `Client.pump` runs at most three rounds (`Pumped` with fuel 3). -/
theorem pump_spec (entropy : E) (c c' : Client B M V D W S OFFERS OUT)
    (h : Client.pump asRef cl inst EInst c entropy = ok c') :
    ∃ rest, Pumped asRef cl inst EInst entropy 3 c c' rest := by
  unfold Client.pump at h
  exact pump_loop_spec asRef cl inst EInst entropy 3 3#u8 c c' rfl h

/-- A call, with the checks its own stage passed: it did nothing
(`Untaken`), or it ran its own stage and then the pump. -/
def CallSpec (entropy : E) (c : Client B M V D W S OFFERS OUT) (a : Action B)
    (o : Observation B) (c' : Client B M V D W S OFFERS OUT)
    (ss : List (Stage (Client B M V D W S OFFERS OUT))) : Prop :=
  (Untaken c a o ∧ ss = [] ∧ c' = c) ∨
  match a with
  | .Tick ms =>
    o = .Consumed ∧ Client.within asRef cl inst c = ok true ∧
      ∃ n rest, n.val = c.now.val + ms.val ∧ n.val ≤ 2 ^ 62 ∧
        Pumped asRef cl inst EInst entropy 3 { c with now := n } c' rest ∧
        ss = ⟨c, none, { c with now := n }⟩ :: rest
  | .Receive m =>
    o = .Consumed ∧ Client.within asRef cl inst c = ok true ∧
      Client.room asRef cl inst c = ok true ∧
      ∃ c₁ rest, Client.input asRef cl inst EInst c entropy m = ok c₁ ∧
        Pumped asRef cl inst EInst entropy 3 c₁ c' rest ∧
        ss = ⟨c, (match c.phase with
          | .Stopped => none
          | _ => some (.recv (msgOf asRef m) false c.now.val)), c₁⟩ :: rest
  | .Probe addr r =>
    o = .Consumed ∧ Client.within asRef cl inst c = ok true ∧
      Client.output_room asRef cl inst c = ok true ∧
      (∃ l, c.candidate = some l ∧ l.configuration.address = addr) ∧
      ∃ c₁ rest,
        (match r with
          | .Clear => Client.bind asRef cl inst c = ok c₁
          | .InUse => Client.decline asRef cl inst EInst c entropy = ok c₁) ∧
        Pumped asRef cl inst EInst entropy 3 c₁ c' rest ∧
        ss = ⟨c, some (.checked (match r with | .Clear => false | .InUse => true) c.now.val), c₁⟩ ::
          rest
  | .Command cmd =>
    o = .Consumed ∧ Client.within asRef cl inst c = ok true ∧
      Client.output_room asRef cl inst c = ok true ∧
      ∃ c₁ rest, Client.apply asRef cl inst EInst c entropy cmd = ok (.Consumed, c₁) ∧
        Pumped asRef cl inst EInst entropy 3 c₁ c' rest ∧
        ss = ⟨c, some (commandEvent cmd c c₁), c₁⟩ :: rest
  | .Drain =>
    (∃ x, o = .Output (some x)) ∧ Client.within asRef cl inst c = ok true ∧
      ∃ q x ra rest,
        fictionet_core.queue.Queue.pop c.outputs = ok (some x, q) ∧
        (if c.release_ahead > 0#usize then c.release_ahead - 1#usize else ok c.release_ahead) =
          ok ra ∧
        Pumped asRef cl inst EInst entropy 3 { c with outputs := q, release_ahead := ra } c' rest ∧
        ss = ⟨c, none, { c with outputs := q, release_ahead := ra }⟩ :: rest

/-- A call as `CallSpec` cuts it is a call as `StagesOf` cuts it. -/
theorem callSpec_stagesOf (entropy : E) (c : Client B M V D W S OFFERS OUT) (a : Action B)
    (o : Observation B) (c' : Client B M V D W S OFFERS OUT)
    (ss : List (Stage (Client B M V D W S OFFERS OUT)))
    (h : CallSpec asRef cl inst EInst entropy c a o c' ss) :
    StagesOf asRef cl inst EInst entropy c a o c' ss := by
  rcases h with h | h
  · exact Or.inl h
  · right
    cases a with
    | Tick ms =>
      obtain ⟨ho, -, n, ⟨rest, hn, -, ⟨hp, hss⟩⟩⟩ := h
      exact ⟨ho, n, rest, ⟨hn, hp, hss⟩⟩
    | Receive m =>
      obtain ⟨ho, -, -, ⟨c₁, rest, hi, ⟨hp, hss⟩⟩⟩ := h
      exact ⟨ho, c₁, rest, ⟨hi, hp, hss⟩⟩
    | Probe addr r =>
      obtain ⟨ho, -, -, ⟨hl, c₁, rest, ⟨hr, hp, hss⟩⟩⟩ := h
      exact ⟨ho, hl, c₁, ⟨rest, hr, hp, hss⟩⟩
    | Command cmd =>
      obtain ⟨ho, -, -, ⟨c₁, rest, happ, ⟨hp, hss⟩⟩⟩ := h
      exact ⟨ho, c₁, rest, ⟨happ, hp, hss⟩⟩
    | Drain =>
      obtain ⟨ho, -, q, ⟨x, ra, rest, ⟨hpop, -, hp, hss⟩⟩⟩ := h
      exact ⟨ho, q, x, ⟨ra, rest, hpop, ⟨hp, hss⟩⟩⟩

/-- `Client.tick`: refused with the client unchanged, or the clock moved
within `LIMIT` and the pump run. -/
theorem tick_spec (entropy : E) (c c' : Client B M V D W S OFFERS OUT) (ms : U64) (b : Bool)
    (h : Client.tick asRef cl inst EInst c entropy ms = ok (b, c')) :
    (b = false ∧ c' = c) ∨
    (b = true ∧ Client.within asRef cl inst c = ok true ∧
      ∃ n, n.val = c.now.val + ms.val ∧ n.val ≤ 2 ^ 62 ∧
        Client.pump asRef cl inst EInst { c with now := n } entropy = ok c') := by
  unfold Client.tick at h
  obtain ⟨w, hw, h⟩ := bind_eq_ok _ _ _ h
  cases w with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h
    exact Or.inl ⟨h.1.symm, h.2.symm⟩
  | true =>
    rw [ite_eq_left_of_eq_true _ _ (eq_self true)] at h
    rw [DhcpEngineClient.limit_eq, bind_ok] at h
    have hnow : c.now.val ≤ 2 ^ 62 := by
      rw [DhcpEngineClient.within_spec] at hw
      simp only [Result.ok.injEq, Bool.and_eq_true, decide_eq_true_eq] at hw
      have := (UScalar.le_equiv _ _).1 hw.1.1
      simpa [DhcpEngineClient.limit_val] using this
    obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec
      (U64.sub_spec (x := 4611686018427387904#u64) (y := c.now)
        (by rw [DhcpEngineClient.limit_val]; exact hnow))
    rw [hi1, bind_ok] at h
    split at h
    · simp only [Result.ok.injEq, Prod.mk.injEq] at h
      exact Or.inl ⟨h.1.symm, h.2.symm⟩
    · rename_i hle
      have hle' : ms.val ≤ i1.val := by
        have := (UScalar.lt_equiv _ _).not.1 hle
        omega
      rw [DhcpEngineClient.limit_val] at hi1v
      obtain ⟨n, hn, hnv⟩ := Library.ok_of_spec
        (U64.add_spec (x := c.now) (y := ms) (by scalar_tac))
      rw [hn, bind_ok] at h
      obtain ⟨c₁, hp, h⟩ := bind_eq_ok _ _ _ h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inr ⟨rfl, hw, n, ⟨hnv, by omega, hp⟩⟩

end Call

/-! # Every call of the DHCP client cuts into stages

The `*_spec` of `Client.receive`, `Client.probe`, `Client.apply`,
`Client.command`, `Client.drain` and `Client.step`: a call either does
nothing, leaving the client as it was, or passes its checks, runs its own
stage and then the pump. `step_spec` puts them together: every call of
`Client.step` from a client whose output queue holds its items has a
`CallSpec` cut. -/


section Step

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- `Client.receive`: the message handed back with the client unchanged, or
taken: the checks passed, `Client.input`, then the pump. -/
theorem receive_spec (entropy : E) (c c' : Client B M V D W S OFFERS OUT) (m : Received B)
    (back : Option (Received B))
    (h : Client.receive asRef cl inst EInst c entropy m = ok (back, c')) :
    (back.isSome = true ∧ c' = c) ∨
    (back = none ∧ Client.within asRef cl inst c = ok true ∧ Client.room asRef cl inst c = ok true ∧
      ∃ c₁, Client.input asRef cl inst EInst c entropy m = ok c₁ ∧
        Client.pump asRef cl inst EInst c₁ entropy = ok c') := by
  unfold Client.receive at h
  obtain ⟨w, hw, h⟩ := bind_eq_ok _ _ _ h
  cases w with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Or.inl ⟨rfl, rfl⟩
  | true =>
    rw [ite_eq_left_of_eq_true _ _ (eq_self true)] at h
    obtain ⟨r, hr, h⟩ := bind_eq_ok _ _ _ h
    cases r with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inl ⟨rfl, rfl⟩
    | true =>
      rw [ite_eq_left_of_eq_true _ _ (eq_self true)] at h
      obtain ⟨c₁, hi, h⟩ := bind_eq_ok _ _ _ h
      obtain ⟨c₂, hp, h⟩ := bind_eq_ok _ _ _ h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inr ⟨rfl, hw, hr, ⟨c₁, hi, hp⟩⟩

/-- `Client.probe`: refused or busy with the client unchanged, a result not
for the address under check taken with the client unchanged, or the checks
passed: `Client.bind` or `Client.decline`, then the pump. -/
theorem probe_spec (entropy : E) (c c' : Client B M V D W S OFFERS OUT) (addr : U32)
    (r : ProbeResult) (a : Answer)
    (h : Client.probe asRef cl inst EInst c entropy addr r = ok (a, c')) :
    (a ≠ .Consumed ∧ c' = c) ∨
    (¬ (∃ l, c.candidate = some l ∧ l.configuration.address = addr) ∧ c' = c) ∨
    (a = .Consumed ∧ Client.within asRef cl inst c = ok true ∧
      Client.output_room asRef cl inst c = ok true ∧
      (∃ l, c.candidate = some l ∧ l.configuration.address = addr) ∧
      ∃ c₁, (match r with
          | .Clear => Client.bind asRef cl inst c = ok c₁
          | .InUse => Client.decline asRef cl inst EInst c entropy = ok c₁) ∧
        Client.pump asRef cl inst EInst c₁ entropy = ok c') := by
  unfold Client.probe at h
  obtain ⟨w, hw, h⟩ := bind_eq_ok _ _ _ h
  cases w with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Or.inl ⟨(fun h => nomatch h), rfl⟩
  | true =>
    rw [ite_eq_left_of_eq_true _ _ (eq_self true)] at h
    obtain ⟨⟨o, checking⟩, hck, h⟩ := bind_eq_ok _ _ _ h
    rw [uncurry_apply_pair] at h
    have ho : o = c.candidate ∧
        (checking = true ↔ ∃ l, c.candidate = some l ∧ l.configuration.address = addr) := by
      cases hc : c.candidate with
      | none =>
        rw [hc] at hck
        simp only [Result.ok.injEq, Prod.mk.injEq] at hck
        obtain ⟨rfl, rfl⟩ := hck
        simp
      | some l =>
        rw [hc] at hck
        simp only [Result.ok.injEq, Prod.mk.injEq] at hck
        obtain ⟨rfl, rfl⟩ := hck
        simp
    obtain ⟨ho, hchk⟩ := ho
    have hself : { c with candidate := o } = c := by subst ho; rfl
    rw [hself] at h
    cases checking with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine Or.inr (Or.inl ⟨fun hx => ?_, rfl⟩)
      have := hchk.2 hx
      cases this
    | true =>
      rw [ite_eq_left_of_eq_true _ _ (eq_self true)] at h
      obtain ⟨b1, hb1, h⟩ := bind_eq_ok _ _ _ h
      cases b1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Or.inl ⟨(fun h => nomatch h), rfl⟩
      | true =>
        rw [ite_eq_left_of_eq_true _ _ (eq_self true)] at h
        obtain ⟨c₁, hc₁, h⟩ := bind_eq_ok _ _ _ h
        obtain ⟨c₂, hp, h⟩ := bind_eq_ok _ _ _ h
        simp only [Result.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine Or.inr (Or.inr ⟨rfl, hw, hb1, ⟨hchk.1 rfl, c₁, ?_, hp⟩⟩)
        cases r <;> exact hc₁

/-- `Client.apply` answers anything but `Consumed` only with the client
unchanged. -/
theorem apply_untaken_spec (entropy : E) (c c₁ : Client B M V D W S OFFERS OUT)
    (cmd : Command B) (a : Answer)
    (h : Client.apply asRef cl inst EInst c entropy cmd = ok (a, c₁)) (ha : a ≠ .Consumed) :
    c₁ = c := by
  unfold Client.apply at h
  cases cmd with
  | Boot saved =>
    cases hp : c.phase <;> rw [hp] at h <;>
      first
      | (simp only [Result.ok.injEq, Prod.mk.injEq] at h; exact h.2.symm)
      | (obtain ⟨x, -, h⟩ := bind_eq_ok _ _ _ h
         simp only [Result.ok.injEq, Prod.mk.injEq] at h
         exact absurd h.1.symm ha)
  | NetworkChanged =>
    obtain ⟨x, -, h⟩ := bind_eq_ok _ _ _ h
    obtain ⟨y, -, h⟩ := bind_eq_ok _ _ _ h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    exact absurd h.1.symm ha
  | Inform address =>
    cases hp : c.phase <;> rw [hp] at h <;>
      first
      | (simp only [Result.ok.injEq, Prod.mk.injEq] at h; exact h.2.symm)
      | (obtain ⟨b, -, h⟩ := bind_eq_ok _ _ _ h
         split at h
         · obtain ⟨x, -, h⟩ := bind_eq_ok _ _ _ h
           simp only [Result.ok.injEq, Prod.mk.injEq] at h
           exact absurd h.1.symm ha
         · simp only [Result.ok.injEq, Prod.mk.injEq] at h; exact h.2.symm)
  | RenewEarly =>
    obtain ⟨b, -, h⟩ := bind_eq_ok _ _ _ h
    split at h
    · obtain ⟨x, -, h⟩ := bind_eq_ok _ _ _ h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      exact absurd h.1.symm ha
    · simp only [Result.ok.injEq, Prod.mk.injEq] at h; exact h.2.symm
  | Release =>
    cases hl : c.lease with
    | none =>
      rw [hl] at h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h; exact h.2.symm
    | some l =>
      rw [hl] at h
      obtain ⟨x, -, h⟩ := bind_eq_ok _ _ _ h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      exact absurd h.1.symm ha

/-- `Client.command`: refused or busy with the client unchanged, or the
checks passed and `Client.apply` took the command, then the pump. -/
theorem command_spec (entropy : E) (c c' : Client B M V D W S OFFERS OUT) (cmd : Command B)
    (a : Answer) (h : Client.command asRef cl inst EInst c entropy cmd = ok (a, c')) :
    (a ≠ .Consumed ∧ c' = c) ∨
    (a = .Consumed ∧ Client.within asRef cl inst c = ok true ∧
      Client.output_room asRef cl inst c = ok true ∧
      ∃ c₁, Client.apply asRef cl inst EInst c entropy cmd = ok (.Consumed, c₁) ∧
        Client.pump asRef cl inst EInst c₁ entropy = ok c') := by
  unfold Client.command at h
  obtain ⟨w, hw, h⟩ := bind_eq_ok _ _ _ h
  cases w with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Or.inl ⟨(fun h => nomatch h), rfl⟩
  | true =>
    rw [ite_eq_left_of_eq_true _ _ (eq_self true)] at h
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok _ _ _ h
    cases b1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inl ⟨(fun h => nomatch h), rfl⟩
    | true =>
      rw [ite_eq_left_of_eq_true _ _ (eq_self true)] at h
      obtain ⟨⟨ans, c₁⟩, happ, h⟩ := bind_eq_ok _ _ _ h
      rw [uncurry_apply_pair] at h
      cases ans with
      | Consumed =>
        obtain ⟨c₂, hp, h⟩ := bind_eq_ok _ _ _ h
        simp only [Result.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Or.inr ⟨rfl, hw, hb1, ⟨c₁, happ, hp⟩⟩
      | Busy =>
        simp only [Result.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Or.inl ⟨(fun h => nomatch h),
          apply_untaken_spec asRef cl inst EInst entropy c c₁ cmd _ happ (fun h => nomatch h)⟩
      | Refused =>
        simp only [Result.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Or.inl ⟨(fun h => nomatch h),
          apply_untaken_spec asRef cl inst EInst entropy c c₁ cmd _ happ (fun h => nomatch h)⟩

/-- `Queue.pop` finds nothing only in a queue that holds nothing, which it
leaves as it was. -/
theorem pop_none_spec {T : Type} {N : Usize} (q q' : fictionet_core.queue.Queue T N)
    (xs : List T) (hq : QueueProofs.Holds q xs)
    (h : fictionet_core.queue.Queue.pop q = ok (none, q')) : q' = q := by
  obtain ⟨q'', hp, -⟩ := QueueProofs.pop_spec q xs hq
  rw [h] at hp
  simp only [Result.ok.injEq, Prod.mk.injEq] at hp
  have hxs : xs = [] := by
    cases xs with
    | nil => rfl
    | cons x _ => simp at hp
  subst hxs
  have hz : q.len = 0#usize := UScalar.eq_of_val_eq (by rw [hq.1]; rfl)
  unfold fictionet_core.queue.Queue.pop at h
  simp only [hz, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h
  exact h.2.symm

/-- `Client.drain`: nothing taken with the client unchanged, or an output
taken, then the pump. -/
theorem drain_spec (entropy : E) (c c' : Client B M V D W S OFFERS OUT)
    (out : Option (Output B)) (hq : QueueProofs.Holds c.outputs (itemsOf c.outputs))
    (h : Client.drain asRef cl inst EInst c entropy = ok (out, c')) :
    (out = none ∧ c' = c) ∨
    (∃ x q ra, out = some x ∧
      fictionet_core.queue.Queue.pop c.outputs = ok (some x, q) ∧
      (if c.release_ahead > 0#usize then c.release_ahead - 1#usize else ok c.release_ahead) =
        ok ra ∧
      Client.pump asRef cl inst EInst { c with outputs := q, release_ahead := ra } entropy =
        ok c') := by
  unfold Client.drain at h
  obtain ⟨w, -, h⟩ := bind_eq_ok _ _ _ h
  cases w with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Or.inl ⟨rfl, rfl⟩
  | true =>
    rw [ite_eq_left_of_eq_true _ _ (eq_self true)] at h
    obtain ⟨⟨o, q⟩, hpop, h⟩ := bind_eq_ok _ _ _ h
    rw [uncurry_apply_pair] at h
    cases o with
    | none =>
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hq' := pop_none_spec c.outputs q _ hq hpop
      subst hq'
      exact Or.inl ⟨rfl, rfl⟩
    | some x =>
      obtain ⟨ra, hra, h⟩ := bind_eq_ok _ _ _ h
      obtain ⟨c₁, hp, h⟩ := bind_eq_ok _ _ _ h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inr ⟨x, q, ra, ⟨rfl, hpop, hra, hp⟩⟩

/-- Every call of `Client.step` from a client whose queue holds its items
has a `CallSpec` cut. -/
theorem step_spec (entropy : E) (c c' : Client B M V D W S OFFERS OUT) (a : Action B)
    (o : Observation B) (hq : QueueProofs.Holds c.outputs (itemsOf c.outputs))
    (h : Client.step asRef cl inst EInst c entropy a = ok (o, c')) :
    ∃ ss, CallSpec asRef cl inst EInst entropy c a o c' ss := by
  cases a with
  | Tick ms =>
    simp only [Client.step] at h
    obtain ⟨⟨b, c₁⟩, ht, h⟩ := bind_eq_ok _ _ _ h
    rw [uncurry_apply_pair] at h
    rcases tick_spec asRef cl inst EInst entropy c c₁ ms b ht with
      ⟨hb, hc₁⟩ | ⟨hb, hw, n, ⟨hn, hle, hp⟩⟩
    · subst hb
      subst c₁
      simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨ho, hc'⟩ := h
      subst o
      subst c'
      exact ⟨[], Or.inl ⟨by simp [Untaken], rfl, rfl⟩⟩
    · subst hb
      rw [ite_eq_left_of_eq_true _ _ (eq_self true), Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨ho, hc'⟩ := h
      subst o
      subst c'
      obtain ⟨rest, hpump⟩ := pump_spec asRef cl inst EInst entropy _ _ hp
      exact ⟨_, Or.inr ⟨rfl, hw, n, ⟨rest, hn, hle, ⟨hpump, rfl⟩⟩⟩⟩
  | Receive m =>
    simp only [Client.step] at h
    unfold Client.receive_step at h
    obtain ⟨w, -, h⟩ := bind_eq_ok _ _ _ h
    cases w with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨ho, hc'⟩ := h
      subst o
      subst c'
      exact ⟨[], Or.inl ⟨by simp [Untaken], rfl, rfl⟩⟩
    | true =>
      rw [ite_eq_left_of_eq_true _ _ (eq_self true)] at h
      obtain ⟨⟨back, c₁⟩, hr, h⟩ := bind_eq_ok _ _ _ h
      rw [uncurry_apply_pair] at h
      rcases receive_spec asRef cl inst EInst entropy c c₁ m back hr with
        ⟨hb, hc₁⟩ | ⟨hb, hw, hroom, ⟨c₂, hi, hp⟩⟩
      · subst c₁
        cases back with
        | none => simp at hb
        | some x =>
          simp only [Result.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨ho, hc'⟩ := h
          subst o
          subst c'
          exact ⟨[], Or.inl ⟨by simp [Untaken], rfl, rfl⟩⟩
      · subst hb
        simp only [Result.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨ho, hc'⟩ := h
        subst o
        subst c'
        obtain ⟨rest, hpump⟩ := pump_spec asRef cl inst EInst entropy _ _ hp
        exact ⟨_, Or.inr ⟨rfl, hw, hroom, ⟨c₂, rest, hi, ⟨hpump, rfl⟩⟩⟩⟩
  | Probe addr r =>
    simp only [Client.step] at h
    obtain ⟨⟨ans, c₁⟩, hp, h⟩ := bind_eq_ok _ _ _ h
    rw [uncurry_apply_pair] at h
    rcases probe_spec asRef cl inst EInst entropy c c₁ addr r ans hp with
      ⟨hne, hc₁⟩ | ⟨hnot, hc₁⟩ | ⟨hans, hw, hroom, ⟨hl, c₂, hr, hpump⟩⟩
    · subst c₁
      cases ans with
      | Consumed => exact absurd rfl hne
      | Busy =>
        simp only [Result.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨ho, hc'⟩ := h
        subst o
        subst c'
        exact ⟨[], Or.inl ⟨by simp [Untaken], rfl, rfl⟩⟩
      | Refused =>
        simp only [Result.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨ho, hc'⟩ := h
        subst o
        subst c'
        exact ⟨[], Or.inl ⟨by simp [Untaken], rfl, rfl⟩⟩
    · subst c₁
      have hu : ∀ o', Untaken c (.Probe addr r) o' := fun _ => Or.inr hnot
      cases ans <;> simp only [Result.ok.injEq, Prod.mk.injEq] at h <;>
        exact ⟨[], Or.inl ⟨hu _, rfl, h.2.symm⟩⟩
    · subst hans
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨ho, hc'⟩ := h
      subst o
      subst c'
      obtain ⟨rest, hpp⟩ := pump_spec asRef cl inst EInst entropy _ _ hpump
      exact ⟨_, Or.inr ⟨rfl, hw, hroom, ⟨hl, c₂, rest, ⟨hr, hpp, rfl⟩⟩⟩⟩
  | Command cmd =>
    simp only [Client.step] at h
    obtain ⟨⟨ans, c₁⟩, hc, h⟩ := bind_eq_ok _ _ _ h
    rw [uncurry_apply_pair] at h
    rcases command_spec asRef cl inst EInst entropy c c₁ cmd ans hc with
      ⟨hne, hc₁⟩ | ⟨hans, hw, hroom, ⟨c₂, happ, hp⟩⟩
    · subst c₁
      cases ans with
      | Consumed => exact absurd rfl hne
      | Busy =>
        simp only [Result.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨ho, hc'⟩ := h
        subst o
        subst c'
        exact ⟨[], Or.inl ⟨by simp [Untaken], rfl, rfl⟩⟩
      | Refused =>
        simp only [Result.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨ho, hc'⟩ := h
        subst o
        subst c'
        exact ⟨[], Or.inl ⟨by simp [Untaken], rfl, rfl⟩⟩
    · subst hans
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨ho, hc'⟩ := h
      subst o
      subst c'
      obtain ⟨rest, hpump⟩ := pump_spec asRef cl inst EInst entropy _ _ hp
      exact ⟨_, Or.inr ⟨rfl, hw, hroom, ⟨c₂, rest, happ, ⟨hpump, rfl⟩⟩⟩⟩
  | Drain =>
    simp only [Client.step] at h
    unfold Client.drain_step at h
    obtain ⟨w, hw, h⟩ := bind_eq_ok _ _ _ h
    cases w with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨ho, hc'⟩ := h
      subst o
      subst c'
      exact ⟨[], Or.inl ⟨Or.inr rfl, rfl, rfl⟩⟩
    | true =>
      rw [ite_eq_left_of_eq_true _ _ (eq_self true)] at h
      obtain ⟨⟨out, c₁⟩, hd, h⟩ := bind_eq_ok _ _ _ h
      rw [uncurry_apply_pair] at h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨ho, hc'⟩ := h
      subst o
      subst c'
      rcases drain_spec asRef cl inst EInst entropy c c₁ out hq hd with
        ⟨hout, hc₁⟩ | ⟨x, q, ra, ⟨hout, hpop, hra, hp⟩⟩
      · subst hout
        subst c₁
        exact ⟨[], Or.inl ⟨Or.inl rfl, rfl, rfl⟩⟩
      · subst hout
        obtain ⟨rest, hpump⟩ := pump_spec asRef cl inst EInst entropy _ _ hp
        exact ⟨_, Or.inr ⟨⟨x, rfl⟩, hw, q, ⟨x, ra, rest, ⟨hpop, hra, hpump, rfl⟩⟩⟩⟩

end Step

end DhcpClientView
