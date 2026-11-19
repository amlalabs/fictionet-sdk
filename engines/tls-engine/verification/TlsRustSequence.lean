import FictionetEngineTls
import TlsEngineSpec
import TlsRustRecord

open Aeneas Aeneas.Std Result
open fictionet_engine_tls.record

namespace TlsRust.Sequence

/-- The exhausted marker represents the one sequence count past the u64
range, which the spec uses for an exhausted direction. -/
def count {A : Type} (traffic : Traffic A) : Nat :=
  if traffic.exhausted then 2 ^ 64 else traffic.sequence.val

def limit : UsageLimit → Nat
  | .Records n => n.val
  | .SequenceSpace => 2 ^ 64

def permits {A : Type} (traffic : Traffic A) (kind : U8) : Prop :=
  count traffic < limit traffic.write_limit ∧
    count traffic + TlsEngine.recordReserve (byte kind) < limit traffic.write_limit

/-- The installed expansion comes from the keyed cipher. Installation
rejects a width beyond the TLSCiphertext overhead limit. -/
theorem new_expansion {A : Type} (inst : Aead A) (cipher : A) (iv : Array U8 12#usize)
    (usage : UsageLimit) (width : Usize) (service : inst.expansion cipher = ok width) :
    Traffic.new inst cipher iv usage = ok
      (if width.val ≤ 255 then some ⟨cipher, iv, 0#u64, usage, width, false⟩ else none) := by
  by_cases fits : width.val ≤ 255
  · have large : ¬ 255 < width.val := by omega
    simp [Traffic.new, service, EXPANSION_LIMIT, UScalar.lt_equiv, fits, large]
  · have large : 255 < width.val := by omega
    simp [Traffic.new, service, EXPANSION_LIMIT, UScalar.lt_equiv, fits, large]

/-- The Rust write-budget check reserves a handshake and alert after
application data, and an alert after a handshake record. -/
theorem write_available_agrees {A : Type} (inst : Aead A) (traffic : Traffic A) (kind : U8) :
    Traffic.write_available inst traffic kind ⦃ allowed => allowed = true ↔ permits traffic kind ⦄ := by
  have reserve : TlsEngine.recordReserve (byte kind) =
      if kind = 21#u8 then 0 else if kind = 22#u8 then 1 else 2 := by
    simp [TlsEngine.recordReserve, ← UInt8.toNat_inj, byte_toNat, UScalar.eq_equiv]
  have selected : write_reserve kind =
      ok (if kind = 21#u8 then 0#u64 else if kind = 22#u8 then 1#u64 else 2#u64) := by
    unfold write_reserve
    split <;> simp_all [UScalar.eq_equiv_bv_eq]
  unfold Traffic.write_available
  by_cases alert : kind = 21#u8 <;> by_cases handshake : kind = 22#u8
  all_goals simp only [selected, alert, handshake, ite_false, bind_ok]
  all_goals cases exhausted : traffic.exhausted <;> cases hlim : traffic.write_limit
  all_goals simp only [exhausted, hlim, Bool.false_eq_true, ite_false, ite_true,
    permits, limit, count, reserve, alert, handshake]
  all_goals step*
  all_goals simp_all [U64.rMax]
  all_goals step*
  all_goals simp_all [U64.rMax]
  all_goals scalar_tac

/-- Advancing an available nonce increments the mathematical sequence by
one, including when the last u64 nonce exhausts the direction. -/
theorem advance_agrees {A : Type} (inst : Aead A) (traffic : Traffic A)
    (available : traffic.exhausted = false) :
    Traffic.advance inst traffic ⦃ next => count next = count traffic + 1 ∧
      next.aead = traffic.aead ∧ next.iv = traffic.iv ∧
      next.write_limit = traffic.write_limit ∧ next.expansion = traffic.expansion ⦄ := by
  unfold Traffic.advance
  split
  · rename_i maximum
    simp [count, available, maximum, U64.rMax]
  · rename_i below
    have canAdd : traffic.sequence.val + 1 ≤ U64.max := by
      have upper : traffic.sequence.val ≤ U64.rMax := traffic.sequence.hrBounds
      have different : traffic.sequence.val ≠ U64.rMax := by
        intro same
        apply below
        apply (UScalar.eq_equiv _ _).mpr
        simpa using same
      simp only [U64.max_eq, U64.rMax] at *
      omega
    step as ⟨i, increment⟩
    simp [count, available, increment]

/-- A rejected write at the key budget does not change either the traffic
state or the caller-owned record bytes. -/
theorem seal_limit_refuses {A : Type} (inst : Aead A) (traffic : Traffic A)
    (kind : U8) (wire : Slice U8) (content padding : Usize) (blocked : ¬ permits traffic kind) :
    Traffic.seal inst traffic kind wire content padding =
      ok (.Err .SequenceLimit, traffic, wire) := by
  have checked := write_available_agrees inst traffic kind
  cases check : Traffic.write_available inst traffic kind with
  | ret available =>
    have unavailable : available = false := by
      cases available <;> simp_all
    simp [Traffic.seal, check, unavailable]
  | vis _ _ => simp_all
  | div => simp_all

/-- An exhausted alert key returns before allocating an output buffer or
modifying its traffic state. -/
theorem protect_alert_limit_refuses {A : Type} (inst : Aead A) (traffic : Traffic A)
    (level code : U8) (blocked : ¬ permits traffic 21#u8) :
    Traffic.protect_alert inst traffic level code = ok (none, traffic) := by
  have checked := write_available_agrees inst traffic 21#u8
  cases check : Traffic.write_available inst traffic 21#u8 with
  | ret available =>
    have unavailable : available = false := by cases available <;> simp_all
    simp [Traffic.protect_alert, check, unavailable]
  | vis _ _ => simp_all
  | div => simp_all

private def sequenceFixture : Aead Unit where
  expansion _ := ok 16#usize
  «seal» _ _ wire _ := ok wire
  «open» _ _ wire _ := ok (false, wire)

/-- At the final nonce the translated gate refuses application data and
still allows an alert. Advancing consumes the last nonce exactly. -/
theorem last_nonce_witness (iv : Array U8 12#usize) :
    let traffic : Traffic Unit := ⟨(), iv, core.num.U64.MAX, .SequenceSpace, 16#usize, false⟩
    Traffic.write_available sequenceFixture traffic 23#u8 = ok false ∧
    Traffic.write_available sequenceFixture traffic 21#u8 = ok true ∧
    Traffic.advance sequenceFixture traffic = ok { traffic with exhausted := true } ∧
    Traffic.next_sequence sequenceFixture { traffic with exhausted := true } = ok none := by
  have application : write_reserve 23#u8 = ok 2#u64 := by rfl
  have alert : write_reserve 21#u8 = ok 0#u64 := by rfl
  have reserveTwo : core.num.U64.MAX - 2#u64 = ok (U64.rMax - 2)#u64 := by rfl
  have reserveZero : core.num.U64.MAX - 0#u64 = ok core.num.U64.MAX := by rfl
  simp [Traffic.write_available, application, alert, reserveTwo, reserveZero, Traffic.advance, Traffic.next_sequence,
    U64.rMax]

#print axioms write_available_agrees
#print axioms advance_agrees
#print axioms seal_limit_refuses
#print axioms protect_alert_limit_refuses
#print axioms last_nonce_witness

end TlsRust.Sequence
