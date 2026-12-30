import DhcpEngine.Effect.Client.Command
import DhcpEngine.Effect.Client.Probe
import DhcpEngine.Effect.Client.Receive
import DhcpEngine.Effect.Client.Tick
import DhcpEngine.Effect.Client.PumpLoop
import DhcpEngine.Effect.Client.Step
import DhcpEngine.Effect.Client.Drain
import DhcpEngine.Effect.Client.Apply
import DhcpEngine.Effect.Client.Renewable
import DhcpEngine.Effect.Values.Address
import DhcpEngine.Lemmas.Client.Stage
import DhcpEngine.Effect.Client.FireTimer

/-! # Local operations and the timers they enable -/

open Aeneas Aeneas.Std Result DhcpEngineRfc
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)

namespace DhcpClientView

section Call

variable {B M O Q V W S E : Type}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S) (EInst : Entropy E)

/-- A run of the pump's loop with `k` rounds left runs the rounds `Pumped`
names. -/
theorem pumped_of_run (entropy : E) :
    ∀ (k : Nat) (r : U8) (c c' : Client B M O Q V W S), r.val = k →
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
      have hc₁ := DhcpClientStart.fire_false asRef cl inst EInst entropy c _ hf
      subst hc₁
      cases rest with
      | spent _ => exact ⟨[], .idle k _ hf⟩
      | idle h0 _ _ => exact absurd h0 (by decide)
      | fired h0 _ _ _ => exact absurd h0 (by decide)
    | fired hg hf hs rest =>
      obtain ⟨rest', hp⟩ := pumped_of_run entropy k _ _ c' (by omega) rest
      obtain ⟨t, ht⟩ := DhcpClientStart.fire_true asRef cl inst EInst entropy c _ hf
      exact ⟨_, .fired k c _ c' rest' t ht hf hp⟩

/-- `Client.pump` runs at most three rounds (`Pumped` with fuel 3). -/
theorem pump_spec (entropy : E) (c c' : Client B M O Q V W S)
    (h : Client.pump asRef cl inst EInst c entropy = ok c') :
    ∃ rest, Pumped asRef cl inst EInst entropy 3 c c' rest :=
  pumped_of_run asRef cl inst EInst entropy 3 3#u8 c c' rfl
    ((DhcpEffect.pump_effect asRef cl inst EInst c entropy c').mp h)


/-- Each operation records its own checks and the exact stages of its pump. -/
inductive CallSpec (entropy : E) (c : Client B M O Q V W S) :
    Action B → Observation B → Client B M O Q V W S →
      List (Stage (Client B M O Q V W S)) → Prop where
  | idle {a o} (untaken : clUntaken inst c a o) : CallSpec entropy c a o c []
  | tick {ms n : U64} {rest last}
      (within : Client.within asRef cl inst c = ok true)
      (time : n.val = c.now.val + ms.val) (bound : n.val ≤ 2 ^ 62)
      (pump : Pumped asRef cl inst EInst entropy 3 { c with now := n } last rest) :
      CallSpec entropy c (.Tick ms) .Consumed last (⟨c, none, { c with now := n }⟩ :: rest)
  | receive {m mid rest last}
      (within : Client.within asRef cl inst c = ok true) (room : Client.room asRef cl inst c = ok true)
      (input : Client.input asRef cl inst EInst c entropy m = ok mid)
      (pump : Pumped asRef cl inst EInst entropy 3 mid last rest) :
      CallSpec entropy c (.Receive m) .Consumed last
        (⟨c, (match c.phase with
          | .Stopped => none
          | _ => some (.recv (msgOf asRef m) false c.now.val)), mid⟩ :: rest)
  | probe {addr r mid rest last}
      (within : Client.within asRef cl inst c = ok true)
      (room : Client.output_room asRef cl inst c = ok true)
      (checks : ∃ l, c.candidate = some l ∧ l.configuration.address = addr)
      (result : match r with
        | ProbeResult.Clear => Client.bind asRef cl inst c = ok mid
        | ProbeResult.InUse => Client.decline asRef cl inst EInst c entropy = ok mid)
      (pump : Pumped asRef cl inst EInst entropy 3 mid last rest) :
      CallSpec entropy c (.Probe addr r) .Consumed last
        (⟨c, some (.checked (match r with | .Clear => false | .InUse => true) c.now.val), mid⟩ :: rest)
  | command {cmd mid rest last}
      (within : Client.within asRef cl inst c = ok true)
      (room : Client.output_room asRef cl inst c = ok true)
      (apply : Client.apply asRef cl inst EInst c entropy cmd = ok (.Consumed, mid))
      (pump : Pumped asRef cl inst EInst entropy 3 mid last rest) :
      CallSpec entropy c (.Command cmd) .Consumed last (⟨c, some (commandEvent cmd c mid), mid⟩ :: rest)
  | give {x q ra rest last}
      (within : Client.within asRef cl inst c = ok true)
      (pop : fictionet_core.queue.Ring.pop inst.coreconvertAsRefSelf_OutputsSliceOptionOutputInst
        inst.coreconvertAsMutSelf_OutputsSliceOptionOutputInst c.outputs = ok (some x, q))
      (ahead : (if c.release_ahead > 0#usize then c.release_ahead - 1#usize else ok c.release_ahead) =
        ok ra)
      (pump : Pumped asRef cl inst EInst entropy 3 { c with outputs := q, release_ahead := ra }
        last rest) :
      CallSpec entropy c .Drain (.Output (some x)) last
        (⟨c, none, { c with outputs := q, release_ahead := ra }⟩ :: rest)

theorem advance_spec (entropy : E) (c c' : Client B M O Q V W S) (ms : U64)
    (run : Client.advance asRef cl inst EInst c entropy ms = ok (true, c')) :
    ∃ ss, CallSpec asRef cl inst EInst entropy c (.Tick ms) .Consumed c' ss := by
  cases (DhcpEffect.tick_effect asRef cl inst EInst c entropy ms (true, c')).mp run with
  | ticked hw fits hn hp =>
    have hi := fits.bound
    have hroom := fits.room
    have hle := (UScalar.lt_equiv _ _).not.1 fits.near
    rw [DhcpEngineClient.limit_eq] at hi
    cases DhcpEffect.ok_inj hi
    rw [DhcpEngineClient.limit_val] at hroom
    obtain ⟨rest, pumped⟩ := pump_spec asRef cl inst EInst entropy _ _ hp
    exact ⟨_, .tick hw hn (by omega) pumped⟩

/-- `Client.apply` answers anything but `Consumed` only with the client
unchanged. -/
theorem apply_untaken_spec (entropy : E) (c c₁ : Client B M O Q V W S)
    (cmd : Command B) (a : Answer)
    (h : Client.apply asRef cl inst EInst c entropy cmd = ok (a, c₁)) (ha : a ≠ .Consumed) :
    c₁ = c ∧ a = .Refused ∧ clInvalid c cmd := by
  cases (DhcpEffect.apply_effect asRef cl inst EInst c entropy cmd (a, c₁)).mp h with
  | boot_refused phase => exact ⟨rfl, rfl, phase⟩
  | inform_refused phase => exact ⟨rfl, rfl, Or.inl phase⟩
  | inform_not_host _ host =>
    rw [DhcpEngineValues.host_address_spec] at host
    exact ⟨rfl, rfl, Or.inr (DhcpEffect.ok_inj host)⟩
  | renew_refused r =>
    have renew := (DhcpEffect.renewable_effect asRef cl inst c false).mp r
    exact ⟨rfl, rfl, fun valid => Bool.false_ne_true (renew.mpr valid)⟩
  | release_refused lease => exact ⟨rfl, rfl, lease⟩
  | _ => exact absurd rfl ha

/-- `Ring.pop` finds nothing only in a queue that holds nothing, which it
leaves as it was. -/
theorem pop_none_spec {q q' : fictionet_core.queue.Ring (Output B) Q} {xs : List (Output B)}
    (hq : Queued inst OUT q xs)
    (h : fictionet_core.queue.Ring.pop inst.coreconvertAsRefSelf_OutputsSliceOptionOutputInst
        inst.coreconvertAsMutSelf_OutputsSliceOptionOutputInst q = ok (none, q')) : q' = q ∧ q.len.val = 0 := by
  cases xs with
  | nil =>
    refine ⟨(Prod.mk.inj (DhcpEffect.ok_inj (h.symm.trans (RingProofs.pop_nil hq.2)))).2, ?_⟩
    obtain ⟨-, _, -, -, count, -⟩ := hq
    exact count
  | cons x _ =>
    obtain ⟨q'', hp, -⟩ := RingProofs.pop_spec hq.1 hq.2
    simp [h] at hp

end Call

end DhcpClientView
