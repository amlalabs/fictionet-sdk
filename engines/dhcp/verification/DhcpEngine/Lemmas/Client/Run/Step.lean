import DhcpEngine.Effect.Client.Receive
import DhcpEngine.Effect.Client.Tick
import DhcpEngine.Effect.Client.PumpLoop
import DhcpEngine.Effect.Client.Step
import DhcpEngine.Effect.Client.ReceiveStep
import DhcpEngine.Effect.Client.DrainStep
import DhcpEngine.Effect.Client.Drain
import DhcpEngine.Effect.Queue.Pop
import DhcpEngine.Effect.Client.Apply
import DhcpEngine.Lemmas.Client.Stage
import DhcpEngine.Effect.Client.FireTimer

/-! # A call of the DHCP client cut into its stages

Per-function `*_spec` lemmas for the entry points of `Client.step`
(`engines/dhcp/src/lib.rs`): `Client.fire` answers false only with the
client unchanged and true only with a timer due (`fire_false_spec`,
`fire_true_spec`); the pump's loop runs the rounds `Pumped` names
(`pumped_of_run`, `pump_spec`); and each kind of call either does nothing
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
  exact DhcpClientStart.fire_ordinary_false asRef cl inst EInst entropy c c₁ t h

/-- `Client.fire` answers false only with the client unchanged. -/
theorem fire_false_spec (entropy : E) (c c₁ : Client B M V D W S OFFERS OUT)
    (h : Client.fire asRef cl inst EInst c entropy = ok (false, c₁)) : c₁ = c := by
  exact DhcpClientStart.fire_false asRef cl inst EInst entropy c c₁ h

/-- `Client.fire` answers true only when a timer is due. -/
theorem fire_true_spec (entropy : E) (c c₁ : Client B M V D W S OFFERS OUT)
    (h : Client.fire asRef cl inst EInst c entropy = ok (true, c₁)) :
    ∃ t, Client.timer asRef cl inst c = ok (some t) := by
  exact DhcpClientStart.fire_true asRef cl inst EInst entropy c c₁ h

/-- A run of the pump's loop with `k` rounds left runs the rounds `Pumped`
names. -/
theorem pumped_of_run (entropy : E) :
    ∀ (k : Nat) (r : U8) (c c' : Client B M V D W S OFFERS OUT), r.val = k →
      DhcpEffect.PumpLoopRun asRef cl inst EInst entropy c r c' →
      ∃ rest, Pumped asRef cl inst EInst entropy k c c' rest
  | 0, r, c, c', hr, run => by
    have hn : ¬ r > 0#u8 := by
      intro hg
      have := (UScalar.lt_equiv _ _).1 hg
      have h0 : (0#u8).val = 0 := rfl
      omega
    cases run with
    | spent _ => exact ⟨[], .spent c⟩
    | idle hg _ _ => exact absurd hg hn
    | fired hg _ _ _ => exact absurd hg hn
  | k + 1, r, c, c', hr, run => by
    have hgt : r > 0#u8 := (UScalar.lt_equiv _ _).2 (by rw [hr]; simp)
    cases run with
    | spent hn => exact absurd hgt hn
    | idle hg hf rest =>
      have hc₁ := fire_false_spec asRef cl inst EInst entropy c _ hf
      subst hc₁
      cases rest with
      | spent _ => exact ⟨[], .idle k _ hf⟩
      | idle h0 _ _ => exact absurd h0 (by decide)
      | fired h0 _ _ _ => exact absurd h0 (by decide)
    | fired hg hf hs rest =>
      obtain ⟨rest', hp⟩ := pumped_of_run entropy k _ _ c' (by omega) rest
      obtain ⟨t, ht⟩ := fire_true_spec asRef cl inst EInst entropy c _ hf
      exact ⟨_, .fired k c _ c' rest' t ht hf hp⟩

/-- `Client.pump` runs at most three rounds (`Pumped` with fuel 3). -/
theorem pump_spec (entropy : E) (c c' : Client B M V D W S OFFERS OUT)
    (h : Client.pump asRef cl inst EInst c entropy = ok c') :
    ∃ rest, Pumped asRef cl inst EInst entropy 3 c c' rest :=
  pumped_of_run asRef cl inst EInst entropy 3 3#u8 c c' rfl
    ((DhcpEffect.pump_effect asRef cl inst EInst c entropy c').mp h)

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
  cases (DhcpEffect.tick_effect asRef cl inst EInst c entropy ms (b, c')).mp h with
  | outside hw => exact Or.inl ⟨rfl, rfl⟩
  | too_far hw hi hroom hf => exact Or.inl ⟨rfl, rfl⟩
  | @ticked i left n c₁ hw hi hroom hf hn hp =>
    rw [DhcpEngineClient.limit_eq] at hi
    cases DhcpEffect.ok_inj hi
    have hle' : ms.val ≤ left.val := by
      have := (UScalar.lt_equiv _ _).not.1 hf
      omega
    rw [DhcpEngineClient.limit_val] at hroom
    exact Or.inr ⟨rfl, hw, n, ⟨hn, by omega, hp⟩⟩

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
  cases (DhcpEffect.receive_effect asRef cl inst EInst c entropy m (back, c')).mp h with
  | outside hw => exact Or.inl ⟨rfl, rfl⟩
  | full hw hr => exact Or.inl ⟨rfl, rfl⟩
  | taken hw hr hi hp => exact Or.inr ⟨rfl, hw, hr, ⟨_, hi, hp⟩⟩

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
  cases (DhcpEffect.apply_effect asRef cl inst EInst c entropy cmd (a, c₁)).mp h <;>
    first
    | rfl
    | exact absurd rfl ha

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
  cases (DhcpEffect.pop_effect q (none, q')).mp h with
  | empty _ => rfl
  | outside _ _ => rfl
  | taken hl _ _ _ _ => exact absurd hz hl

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
  cases (DhcpEffect.drain_effect asRef cl inst EInst c entropy (out, c')).mp h with
  | outside _ => exact Or.inl ⟨rfl, rfl⟩
  | empty _ hp =>
    have hq' := pop_none_spec c.outputs _ _ hq hp
    subst hq'
    exact Or.inl ⟨rfl, rfl⟩
  | taken _ hp hra hpump => exact Or.inr ⟨_, _, _, rfl, hp, hra, hpump⟩

/-- Every call of `Client.step` from a client whose queue holds its items
has a `CallSpec` cut. -/
theorem step_spec (entropy : E) (c c' : Client B M V D W S OFFERS OUT) (a : Action B)
    (o : Observation B) (hq : QueueProofs.Holds c.outputs (itemsOf c.outputs))
    (h : Client.step asRef cl inst EInst c entropy a = ok (o, c')) :
    ∃ ss, CallSpec asRef cl inst EInst entropy c a o c' ss := by
  cases (DhcpEffect.step_effect asRef cl inst EInst c entropy a (o, c')).mp h with
  | ticked ht =>
    rcases tick_spec asRef cl inst EInst entropy c _ _ _ ht with ⟨hb, -⟩ | ⟨-, hw, n, hn, hle, hp⟩
    · cases hb
    · obtain ⟨rest, hpump⟩ := pump_spec asRef cl inst EInst entropy _ _ hp
      exact ⟨_, Or.inr ⟨rfl, hw, n, ⟨rest, hn, hle, ⟨hpump, rfl⟩⟩⟩⟩
  | tick_refused ht =>
    rcases tick_spec asRef cl inst EInst entropy c _ _ _ ht with ⟨-, hc⟩ | ⟨hb, -⟩
    · subst hc
      exact ⟨[], Or.inl ⟨by simp [Untaken], rfl, rfl⟩⟩
    · cases hb
  | received hr =>
    cases (DhcpEffect.receive_step_effect asRef cl inst EInst c entropy _ _).mp hr with
    | refused _ => exact ⟨[], Or.inl ⟨by simp [Untaken], rfl, rfl⟩⟩
    | consumed _ hrc =>
      rcases receive_spec asRef cl inst EInst entropy c _ _ _ hrc with
        ⟨hb, -⟩ | ⟨-, hw, hroom, c₂, hi, hp⟩
      · simp at hb
      · obtain ⟨rest, hpump⟩ := pump_spec asRef cl inst EInst entropy _ _ hp
        exact ⟨_, Or.inr ⟨rfl, hw, hroom, ⟨c₂, rest, hi, ⟨hpump, rfl⟩⟩⟩⟩
    | blocked _ hrc =>
      rcases receive_spec asRef cl inst EInst entropy c _ _ _ hrc with ⟨-, hc⟩ | ⟨hb, -⟩
      · subst hc
        exact ⟨[], Or.inl ⟨by simp [Untaken], rfl, rfl⟩⟩
      · cases hb
  | probed hp =>
    rcases probe_spec asRef cl inst EInst entropy c _ _ _ _ hp with
      ⟨hne, -⟩ | ⟨hnot, hc⟩ | ⟨-, hw, hroom, hl, c₂, hr, hpump⟩
    · exact absurd rfl hne
    · subst hc
      exact ⟨[], Or.inl ⟨Or.inr hnot, rfl, rfl⟩⟩
    · obtain ⟨rest, hpp⟩ := pump_spec asRef cl inst EInst entropy _ _ hpump
      exact ⟨_, Or.inr ⟨rfl, hw, hroom, ⟨hl, c₂, rest, ⟨hr, hpp, rfl⟩⟩⟩⟩
  | probe_busy hp =>
    rcases probe_spec asRef cl inst EInst entropy c _ _ _ _ hp with
      ⟨-, hc⟩ | ⟨hnot, hc⟩ | ⟨hans, -⟩
    · subst hc
      exact ⟨[], Or.inl ⟨by simp [Untaken], rfl, rfl⟩⟩
    · subst hc
      exact ⟨[], Or.inl ⟨Or.inr hnot, rfl, rfl⟩⟩
    · cases hans
  | probe_refused hp =>
    rcases probe_spec asRef cl inst EInst entropy c _ _ _ _ hp with
      ⟨-, hc⟩ | ⟨hnot, hc⟩ | ⟨hans, -⟩
    · subst hc
      exact ⟨[], Or.inl ⟨by simp [Untaken], rfl, rfl⟩⟩
    · subst hc
      exact ⟨[], Or.inl ⟨Or.inr hnot, rfl, rfl⟩⟩
    · cases hans
  | commanded hc =>
    rcases command_spec asRef cl inst EInst entropy c _ _ _ hc with
      ⟨hne, -⟩ | ⟨-, hw, hroom, c₂, happ, hp⟩
    · exact absurd rfl hne
    · obtain ⟨rest, hpump⟩ := pump_spec asRef cl inst EInst entropy _ _ hp
      exact ⟨_, Or.inr ⟨rfl, hw, hroom, ⟨c₂, rest, happ, ⟨hpump, rfl⟩⟩⟩⟩
  | command_busy hc =>
    rcases command_spec asRef cl inst EInst entropy c _ _ _ hc with ⟨-, hc'⟩ | ⟨hans, -⟩
    · subst hc'
      exact ⟨[], Or.inl ⟨by simp [Untaken], rfl, rfl⟩⟩
    · cases hans
  | command_refused hc =>
    rcases command_spec asRef cl inst EInst entropy c _ _ _ hc with ⟨-, hc'⟩ | ⟨hans, -⟩
    · subst hc'
      exact ⟨[], Or.inl ⟨by simp [Untaken], rfl, rfl⟩⟩
    · cases hans
  | drained hd =>
    cases (DhcpEffect.drain_step_effect asRef cl inst EInst c entropy _).mp hd with
    | refused hw => exact ⟨[], Or.inl ⟨Or.inr rfl, rfl, rfl⟩⟩
    | drained hw hdr =>
      rcases drain_spec asRef cl inst EInst entropy c _ _ hq hdr with
        ⟨hout, hc₁⟩ | ⟨x, q, ra, hout, hpop, hra, hp⟩
      · subst hout
        subst hc₁
        exact ⟨[], Or.inl ⟨Or.inl rfl, rfl, rfl⟩⟩
      · subst hout
        obtain ⟨rest, hpump⟩ := pump_spec asRef cl inst EInst entropy _ _ hp
        exact ⟨_, Or.inr ⟨⟨x, rfl⟩, hw, q, ⟨x, ra, rest, ⟨hpop, hra, hpump, rfl⟩⟩⟩⟩

end Step

end DhcpClientView
