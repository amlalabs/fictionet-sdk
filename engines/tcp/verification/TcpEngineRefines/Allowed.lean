import TcpEngineRefines.Valid
import TcpEngineRefines.Rel

/-! # What `valid` accepts, as the spec states it

`config_iff`: the four parts of `valid` accept a configuration (`Valid.lean`)
exactly when the machine's start for it (`startOf`) is a configuration the
spec allows (`TcpSpec.ValidConfig`, RFC 9293 section 3.8.3 and the others
it cites; `TcpSpec.Allowed`, RFC 9293 section 3.8.6.3), its queues hold the
engine's reserves (`Engine.Sized engineReserve`, decision 3), and the
engine's storage holds it (`Sized`).

`Sized` is decision 1's machine sizes (the plan's `Sized`), plus one
engine choice the spec does not make: an initial RTO at most the ceiling
(spec issue E7; RFC 6298 section 2.5 lets an implementation place an upper
bound on the RTO, and the engine's estimator starts inside it).
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp

namespace TcpEngineRefines

/-- The engine's storage holds the configuration: machine sizes only, and
the initial RTO inside the ceiling (E7). -/
structure Sized (c : Config) (st : Storage) : Prop where
  slots : 2 ≤ st.slots.val
  window : 0 < st.recv_words.val ∧ st.recv.val = 64 * st.recv_words.val ∧ st.recv.val < 2 ^ 32
  send : c.send_capacity.val < 2 ^ 40 ∧ c.send_capacity.val ≤ Usize.max ∧
    c.send_capacity.val + 2 ≤ 64 * st.sack_words.val
  receive : c.receive_capacity.val ≤ st.recv.val ∧ c.receive_capacity.val < 2 ^ 32
  path : c.path_mtu.val < 2 ^ 32
  defer : st.ipq.val ≤ st.defer.val
  rto : ∀ cap, c.ceiling = some cap → c.initial_rto.val ≤ cap.val

/-- RFC 9293 section 3.8.6.2.1: Fs and Fr are fractions in `(0, 1]`. -/
theorem frac_iff (n d : Nat) : (0 < (n : Rat) / d ∧ (n : Rat) / d ≤ 1) ↔ (0 < n ∧ n ≤ d) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp; intro h; omega
  · have hd' : (0 : Rat) < d := by exact_mod_cast hd
    rw [div_le_one₀ hd', lt_div_iff₀ hd', zero_mul]
    constructor
    · rintro ⟨a, b⟩; exact ⟨by exact_mod_cast a, by exact_mod_cast b⟩
    · rintro ⟨a, b⟩; exact ⟨by exact_mod_cast a, by exact_mod_cast b⟩

theorem uint64_toNat (x : U64) : (UInt64.ofNat x.val).toNat = x.val := by
  rw [UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by scalar_tac)

variable {B S : Type}

/-- `valid` accepts exactly the configurations the spec allows, whose
queues hold the engine's reserves, and which the engine's storage holds. -/
theorem config_iff (W : World B S) (IPQ USERQ SENT : Usize) (c : Config) (st : Storage)
    (sent : st.sent = SENT) (ipq : st.ipq = IPQ) (userq : st.userq = USERQ)
    (options : st.option_octets.val = W.optionOctets (c.source_route.map route)) :
    (RetriesOk c ∧ SettingsOk c ∧ SegmentsOk c st.option_octets.val ∧ StorageOk c st) ↔
      (TcpSpec.ValidConfig (startOf W IPQ USERQ SENT c).engine.tcb ∧
        TcpSpec.Allowed (startOf W IPQ USERQ SENT c).engine.tcb
          (startOf W IPQ USERQ SENT c).choice ∧
        (startOf W IPQ USERQ SENT c).engine.Sized TcpSpec.engineReserve ∧ Sized c st) := by
  subst sent ipq userq
  have fs := frac_iff c.send_fraction.1.val c.send_fraction.2.val
  have fr := frac_iff c.receive_fraction.1.val c.receive_fraction.2.val
  have dl := uint64_toNat c.delivery_limit
  simp only [RetriesOk, SettingsOk, SegmentsOk, StorageOk, TcpSpec.ValidConfig, TcpSpec.Allowed,
    TcpSpec.Engine.Sized, TcpSpec.engineReserve, startOf, TcpSpec.initial, specConfig,
    configChoice, TcpSpec.Tcb.ipOptionBytes, rttOfConfig, ← options] at fs fr dl ⊢
  have dsb : (byte c.diffserv).toNat = c.diffserv.val := by
    have b := c.diffserv.hBounds
    simp only [UScalarTy.numBits] at b
    simp only [byte, UInt8.toNat_ofNat']
    omega
  constructor
  · rintro ⟨⟨r1, rto, r2, r2syn, r2synr, gran, ceil⟩, ⟨o1, o2, cl, ci, os, ds, ts, dlp, ki, kv, kl,
      ad, fs1, fs2, fr1, fr2⟩, ⟨m1, m2, m3, p1, p2⟩, ⟨s1, s2, s3, s4, s4b, s5, s5b, s6, s7, s8, b1, b2, u1, d1⟩⟩
    refine ⟨⟨r1, ?_, r2syn, r2synr, o1, o2, cl, ci, os, m1, m2, m3, (fs.mpr ⟨fs1, fs2⟩).1,
      (fs.mpr ⟨fs1, fs2⟩).2, (fr.mpr ⟨fr1, fr2⟩).1, (fr.mpr ⟨fr1, fr2⟩).2, Nat.zero_le _, ts, p2,
      gran, rto, rto, ?_, ki, kv, kl, by rw [dl]; exact dlp, s2, p1, by rw [dsb]; exact ds⟩, ?_,
      ⟨by omega, by omega⟩,
      ⟨s1, ⟨s3, s4, s4b⟩, ⟨s5, s5b, s6⟩, ⟨s7, s8⟩, p1, d1, fun x h => (ceil x h).2⟩⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
      exact r2 y hy
    · cases hc : c.ceiling with
      | none => rfl
      | some x => simpa using (ceil x hc).1
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
      exact ad y hy
  · rintro ⟨⟨r1, r2, r2syn, r2synr, o1, o2, cl, ci, os, m1, m2, m3, fsa, fsb, fra, frb, -, ts, p2,
      gran, rto, -, ceilall, ki, kv, kl, dlp, s2, -, dsv⟩, ad, ⟨b, u⟩, sz⟩
    refine ⟨⟨r1, rto, fun y hy => r2 _ (by simp [hy]), r2syn, r2synr, gran, fun x hc => ⟨?_, sz.rto x hc⟩⟩,
      ⟨o1, o2, cl, ci, os, by rw [dsb] at dsv; exact dsv, ts, by rw [dl] at dlp; exact dlp, ki, kv, kl,
        fun d hd => ad _ (by simp [hd]), (fs.mp ⟨fsa, fsb⟩).1, (fs.mp ⟨fsa, fsb⟩).2,
        (fr.mp ⟨fra, frb⟩).1, (fr.mp ⟨fra, frb⟩).2⟩,
      ⟨m1, m2, m3, sz.path, p2⟩,
      ⟨sz.slots, s2, sz.window.1, sz.window.2.1, sz.window.2.2, sz.send.1, sz.send.2.1, sz.send.2.2, sz.receive.1, sz.receive.2,
        by omega, by omega, by omega, sz.defer⟩⟩
    simpa [hc] using ceilall

#print axioms config_iff

/-- `TcpConnection::new`'s check, both ways: `valid` returns, and answers true exactly
when the machine's start is a configuration the spec allows, its queues
hold the engine's reserves, and the engine's storage holds it. A refusal
is the negation of all of that. -/
theorem valid_allowed (W : World B S) (IPQ USERQ SENT : Usize) (c : Config) (st : Storage)
    (sent : st.sent = SENT) (ipq : st.ipq = IPQ) (userq : st.userq = USERQ)
    (options : st.option_octets.val = W.optionOctets (c.source_route.map route)) :
    ∃ b, valid c st = ok b ∧ (b = true ↔
      (TcpSpec.ValidConfig (startOf W IPQ USERQ SENT c).engine.tcb ∧
        TcpSpec.Allowed (startOf W IPQ USERQ SENT c).engine.tcb
          (startOf W IPQ USERQ SENT c).choice ∧
        (startOf W IPQ USERQ SENT c).engine.Sized TcpSpec.engineReserve ∧ Sized c st)) := by
  obtain ⟨b, hb, hp⟩ := TableProofs.ok_of_spec (valid_spec c st)
  exact ⟨b, hb, hp.trans (config_iff W IPQ USERQ SENT c st sent ipq userq options)⟩

#print axioms valid_allowed

end TcpEngineRefines
