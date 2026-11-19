import IpRustTick
import IpRustReport

/-! # One reassembly at a tick: the leaves of the slot loops

`tick` reads every reassembly twice before it changes anything
(`due_reports`, through `expiry_at` and `expiry`) and then removes the due
ones (`expire_slots`, through `slot_report`). These are the per-reassembly
leaves both passes use, against the spec's `due`, `expiryReport` and the
reassembly's charge in `Machine.storage`.

* `keyV6`: the family of an engine key; `key_isV6` against the spec key.
* `expiry_report_spec`: `expiry_report` is the spec's `expiryReport` of the
  reassembly's view, and the report it builds reads the kept invoking
  datagram of the offset-zero fragment.
* `slot_storage_spec`: `slot_storage` is the reassembly's charge,
  `1 + key.storage + Reassembly.storage`.
* `expiry_spec`: `expiry` is `NO_EXPIRY` for a reassembly that is not due;
  for a due one it carries that charge, the family, and whether the report
  (if any) goes and the octets it takes, as `error_goes` decides them. Its
  premise `goesOk` (`error_goes` returns on the report) is what the slot
  loop proves from `Rel.zeroHeaders` with `error_action_spec` (IPv4) and
  `error_goes6_spec` (IPv6). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

section Expiry

variable {B : Type} (bytes : B → List U8)

/-- The family of an engine key. -/
def keyV6 : engine.Key → Bool
  | .V4 .. => false
  | .V6 .. => true

/-- `expiry_report` is `IpSpec.expiryReport` of the reassembly's view: no
report when it is abandoned, has no offset-zero fragment or that fragment is
not reportable; else Time Exceeded (code 1) of the reassembly's family,
quoting the kept invoking datagram. -/
theorem expiry_report_spec {Draft : Type} {draft : Draft → List U8}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (r : engine.Reassembly B) (gs : List (engine.Fragment B)) :
    ∃ o, engine.expiry_report inst.corecloneCloneInst r = ok o ∧
      o.map (reportView bytes) = IpSpec.expiryReport (slot bytes r gs) ∧
      ∀ x, o = some x → x.ipv6 = keyV6 r.key ∧
        ∃ z, r.zero = some z ∧ held bytes x.invoking = held bytes z.invoking ∧
          (HeldIn bytes z.invoking → HeldIn bytes x.invoking) := by
  unfold engine.expiry_report
  cases ha : r.abandoned with
  | true =>
    exact ⟨none, by simp, by simp [IpSpec.expiryReport, slot, ha], by simp⟩
  | false =>
    cases hz : r.zero with
    | none =>
      exact ⟨none, by simp, by simp [IpSpec.expiryReport, slot, ha, hz], by simp⟩
    | some z =>
      cases hr : z.reportable with
      | false =>
        exact ⟨none, by simp [hr], by simp [IpSpec.expiryReport, slot, ha, hz, zero, hr],
          by simp⟩
      | true =>
        obtain ⟨h, hh, hhv, hhin⟩ := held_clone bytes laws z.invoking
        cases hk : r.key with
        | V4 a b c d =>
          refine ⟨some { ipv6 := false, invoking := h,
                           kind := 11#u8, code := 1#u8, pointer := 0#u32 },
            by simp [hr, hh], ?_, ?_⟩
          · simp [IpSpec.expiryReport, slot, ha, hz, zero, hr, hk, key, IpSpec.timeExceeded,
              reportView, hhv]
          · intro x hx
            cases hx
            exact ⟨by simp [keyV6], z, rfl, hhv, hhin⟩
        | V6 a b c =>
          refine ⟨some { ipv6 := true, invoking := h,
                          kind := 3#u8, code := 1#u8, pointer := 0#u32 }, by simp [hr, hh], ?_, ?_⟩
          · simp [IpSpec.expiryReport, slot, ha, hz, zero, hr, hk, key, IpSpec.timeExceeded,
              reportView, hhv]
          · intro x hx
            cases hx
            exact ⟨by simp [keyV6], z, rfl, hhv, hhin⟩

theorem key_storage_spec (k : engine.Key) :
    ∃ c, engine.Key.storage k = ok c ∧ c.val = (key k).storage := by
  unfold engine.Key.storage
  cases k with
  | V4 s d p i => exact ⟨8#u64, rfl, by simp [key, IpSpec.Key.storage, a4, natBytes_length]⟩
  | V6 s d i => exact ⟨32#u64, rfl, by simp [key, IpSpec.Key.storage, a16, natBytes_length]⟩

/-- `reassembly_storage` is `IpSpec.Reassembly.storage` of the view: the
fragments' octets (`held`) and the kept offset-zero header and invoking
datagram. -/
theorem reassembly_storage_spec (inst : core.convert.AsRef B (Slice U8))
    (r : engine.Reassembly B) (gs : List (engine.Fragment B)) (rin : ReassemblyIn bytes r)
    (held_ : r.held.val = IpSpec.storageList (fun f => f.bytes.length) (gs.map (fragment bytes)))
    (small : (slot bytes r gs).2.storage < 2 ^ 64) :
    ∃ n, engine.reassembly_storage inst r = ok n ∧ n.val = (slot bytes r gs).2.storage := by
  unfold engine.reassembly_storage
  cases hz : r.zero with
  | none =>
    exact ⟨r.held, rfl, by simp [slot, IpSpec.Reassembly.storage, hz, held_]⟩
  | some z =>
    obtain ⟨hh, hi⟩ := rin z hz
    obtain ⟨a, ha, hav⟩ := held_len bytes inst z.header hh
    obtain ⟨b, hb, hbv⟩ := held_len bytes inst z.invoking hi
    have st : (slot bytes r gs).2.storage = r.held.val + a.val + b.val := by
      simp [slot, IpSpec.Reassembly.storage, hz, zero, held_, hav, hbv]
      omega
    obtain ⟨i1, h1, v1⟩ := add_ok r.held a (by omega)
    obtain ⟨i2, h2, v2⟩ := add_ok i1 b (by omega)
    exact ⟨i2, by simp [ha, h1, hb, h2], by rw [v2, v1, st]⟩

/-- `slot_storage` is the reassembly's charge in `Machine.storage`: one
row, its key, its fragments' octets and the kept offset-zero header and
invoking datagram. -/
theorem slot_storage_spec (inst : core.convert.AsRef B (Slice U8)) (r : engine.Reassembly B)
    (gs : List (engine.Fragment B)) (rin : ReassemblyIn bytes r)
    (held_ : r.held.val = IpSpec.storageList (fun f => f.bytes.length) (gs.map (fragment bytes)))
    (small : 1 + (slot bytes r gs).1.storage + (slot bytes r gs).2.storage < 2 ^ 64) :
    ∃ n, engine.slot_storage inst r = ok n ∧
      n.val = 1 + (slot bytes r gs).1.storage + (slot bytes r gs).2.storage := by
  unfold engine.slot_storage
  obtain ⟨c, hc, hcv⟩ := key_storage_spec r.key
  have kv : (slot bytes r gs).1 = key r.key := rfl
  rw [kv] at small ⊢
  obtain ⟨i1, h1, v1⟩ := add_ok 1#u64 c (by simp; omega)
  obtain ⟨n, hn, hnv⟩ := reassembly_storage_spec bytes inst r gs rin held_ (by omega)
  obtain ⟨i2, h2, v2⟩ := add_ok i1 n (by simp at v1; omega)
  refine ⟨i2, by simp [hc, h1, hn, h2], ?_⟩
  rw [v2, v1, hnv, hcv]
  simp

/-- `expiry`: a reassembly that is not due (`IpSpec.due`) gives
`NO_EXPIRY`; a due one gives its charge, its family, and, when it has a
report (`IpSpec.expiryReport`), whether `error_goes` sends it with credit
`credit` and the octets it takes; with no report nothing goes. -/
theorem expiry_spec {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (r : engine.Reassembly B) (gs : List (engine.Fragment B))
    (rin : ReassemblyIn bytes r)
    (held_ : r.held.val = IpSpec.storageList (fun f => f.bytes.length) (gs.map (fragment bytes)))
    (small : 1 + (slot bytes r gs).1.storage + (slot bytes r gs).2.storage < 2 ^ 64)
    (now credit : U64) (quote : engine.Quote)
    (goesOk : ∀ rep, engine.expiry_report inst.corecloneCloneInst r = ok (some rep) →
      ∃ goes, engine.Ip.error_goes inst s rep credit quote = ok goes) :
    ∃ x, engine.Ip.expiry inst s r now credit quote = ok x ∧
      x.due = IpSpec.due (conf s.config Q S F H) now.val (slot bytes r gs) ∧
      (x.due = false → x = engine.NO_EXPIRY) ∧
      (x.due = true →
        x.size.val = 1 + (slot bytes r gs).1.storage + (slot bytes r gs).2.storage ∧
        x.ipv6 = keyV6 r.key ∧
        ∃ o, engine.expiry_report inst.corecloneCloneInst r = ok o ∧
          o.map (reportView bytes) = IpSpec.expiryReport (slot bytes r gs) ∧
          (o = none → x.goes = false ∧ x.octets = 0#u64) ∧
          ∀ rep, o = some rep → ∃ goes,
            engine.Ip.error_goes inst s rep credit quote = ok goes ∧
            x.goes = goes.isSome ∧ x.octets = goes.getD 0#u64) := by
  unfold engine.Ip.expiry
  rw [slot_due_spec]
  by_cases d : r.first.val + IpSpec.timeout (conf s.config Q S F H) (key r.key) ≤ now.val
  · have dd : IpSpec.due (conf s.config Q S F H) now.val (slot bytes r gs) = true := by
      simp [IpSpec.due, slot, d]
    obtain ⟨n, hn, hnv⟩ := slot_storage_spec bytes inst.coreconvertAsRefSelfSliceU8Inst r gs rin
      held_ small
    obtain ⟨o, ho, hov, -⟩ := expiry_report_spec bytes laws r gs
    have hoK : ∀ k', r.key = k' →
        engine.expiry_report inst.corecloneCloneInst { r with key := k' } = ok o := by
      intro k' e; rw [← e]; exact ho
    cases o with
    | none =>
      refine ⟨{ due := true, size := n, goes := false, octets := 0#u64, ipv6 := keyV6 r.key },
        ?_, dd.symm, by simp, fun _ => ⟨hnv, rfl, none, ho, hov, by simp, by simp⟩⟩
      cases hk : r.key <;> (rw [hk] at d; simp [d, hn, hoK _ hk, keyV6])
    | some rep =>
      obtain ⟨goes, hg⟩ := goesOk rep ho
      refine ⟨{ due := true, size := n, goes := goes.isSome, ipv6 := keyV6 r.key,
                octets := goes.getD 0#u64 }, ?_, dd.symm, by simp,
        fun _ => ⟨hnv, rfl, some rep, ho, hov, by simp, fun rep' h => ?_⟩⟩
      · cases hk : r.key <;> cases goes <;> (rw [hk] at d; simp [d, hn, hoK _ hk, hg, keyV6])
      · cases h; exact ⟨goes, hg, rfl, rfl⟩
  · have dd : IpSpec.due (conf s.config Q S F H) now.val (slot bytes r gs) = false := by
      simp [IpSpec.due, slot, d]
    refine ⟨engine.NO_EXPIRY, by simp [d], ?_, fun _ => rfl, ?_⟩
    · rw [dd]; simp [engine.NO_EXPIRY]
    · intro h; simp [engine.NO_EXPIRY] at h

end Expiry

end IpRust

#print axioms IpRust.expiry_report_spec
#print axioms IpRust.key_storage_spec
#print axioms IpRust.reassembly_storage_spec
#print axioms IpRust.slot_storage_spec
#print axioms IpRust.expiry_spec
