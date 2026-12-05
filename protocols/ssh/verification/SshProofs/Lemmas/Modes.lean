import SshProofs.Lemmas.RfcMessages

/-! # Encoded terminal modes against the RFC spec

`ssh_connection.check_modes` (`protocols/ssh/src/ssh/connection.rs`)
against `decodeModes` and `ModesSendValid` of the RFC spec (`rfc/ssh`,
RFC 4254 section 8): it accepts exactly the octets `decodeModes` reads,
ending where the reading ends, and it ends them at the end of the octets
exactly when they are modes a sender may send. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

open Aeneas Aeneas.Std Result
open fictionet_proto_ssh

namespace SshModes

open Ssh Ssh.WireProps SshPacket SshCodec SshReaders

/-! ## The spec side -/

/-- The octets of a stop: `TTY_OP_END` and what follows it, or the
undefined opcode and what follows it. -/
def stopOcts : ModesEnd → Bytes
  | .ttyOpEnd after => 0 :: after
  | .undefinedOpcode op after => op :: after

/-- A stop as a reading gives it: an undefined opcode is one of 160 and
above. -/
def StopOk : ModesEnd → Prop
  | .ttyOpEnd _ => True
  | .undefinedOpcode op _ => 160 ≤ op

theorem encU32_beVal (a b c d : UInt8) :
    encU32 (UInt32.ofNat (beVal [a, b, c, d])) = [a, b, c, d] := by
  rw [encU32_ofNat _ (by have := beVal_lt [a, b, c, d]; simpa using this)]
  exact beNat_beVal [a, b, c, d]

theorem beVal_encU32 (x : UInt32) : UInt32.ofNat (beVal (encU32 x)) = x := by
  unfold encU32
  rw [beVal_beNat, Nat.mod_eq_of_lt (by have := x.toNat_lt; simpa using this)]
  exact UInt32.ofNat_toNat

theorem encU32_four (x : UInt32) : ∃ a b c d, encU32 x = [a, b, c, d] := by
  have h := encU32_length x
  match hx : encU32 x, h with
  | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩

/-- A reading of modes is its pairs then its stop. -/
theorem dec_inv : ∀ (X : Bytes) (l : List (UInt8 × UInt32)) (e : ModesEnd),
    decodeModes X = .ok (l, e) →
      (∀ p ∈ l, 1 ≤ p.1 ∧ p.1 ≤ 159) ∧ StopOk e ∧ X = encModePairs l ++ stopOcts e
  | [], l, e, h => by simp [decodeModes] at h
  | op :: r, l, e, h => by
    unfold decodeModes at h
    by_cases h0 : op = 0
    · rw [ite_pos' h0] at h
      cases h
      subst h0
      exact ⟨by simp, trivial, rfl⟩
    · rw [ite_neg' h0] at h
      by_cases h160 : 160 ≤ op
      · rw [ite_pos' h160] at h
        cases h
        exact ⟨by simp, h160, rfl⟩
      · rw [ite_neg' h160] at h
        match r, h with
        | a :: b :: c :: d :: r', h =>
          simp only at h
          cases hr : decodeModes r' with
          | error err =>
            rw [hr] at h
            cases h
          | ok v =>
            obtain ⟨l', e'⟩ := v
            rw [hr] at h
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨hl, hs, hx⟩ := dec_inv r' l' e' hr
            refine ⟨?_, hs, ?_⟩
            · intro p hp
              simp only [List.mem_cons] at hp
              rcases hp with rfl | hp
              · have h1 : op.toNat ≠ 0 := fun e => h0 (UInt8.toNat_inj.mp (by rw [e]; rfl))
                have h2 : ¬ 160 ≤ op.toNat := fun e => h160 (UInt8.le_iff_toNat_le.mpr (by
                  have : (160 : UInt8).toNat = 160 := rfl
                  omega))
                have t1 : (1 : UInt8).toNat = 1 := rfl
                have t159 : (159 : UInt8).toNat = 159 := rfl
                simp only [UInt8.le_iff_toNat_le]
                omega
              · exact hl p hp
            · rw [hx]
              simp only [encModePairs, List.map_cons, List.flatten_cons, encU32_beVal]
              rfl
        | [], h => cases h
        | [_], h => cases h
        | [_, _], h => cases h
        | [_, _, _], h => cases h

/-- Pairs of defined opcodes read as themselves, then the rest reads on. -/
theorem dec_pairs (l : List (UInt8 × UInt32)) (hl : ∀ p ∈ l, 1 ≤ p.1 ∧ p.1 ≤ 159) (T : Bytes)
    (l' : List (UInt8 × UInt32)) (e : ModesEnd) (hT : decodeModes T = .ok (l', e)) :
    decodeModes (encModePairs l ++ T) = .ok (l ++ l', e) := by
  induction l with
  | nil => simpa [encModePairs] using hT
  | cons p l ih =>
    obtain ⟨op, x⟩ := p
    have hp := hl (op, x) (by simp)
    have ih' := ih (fun q hq => hl q (by simp [hq]))
    obtain ⟨a, b, c, d, hx⟩ := encU32_four x
    have h1 := UInt8.le_iff_toNat_le.mp hp.1
    have h2 := UInt8.le_iff_toNat_le.mp hp.2
    have t1 : (1 : UInt8).toNat = 1 := rfl
    have t159 : (159 : UInt8).toNat = 159 := rfl
    have t160 : (160 : UInt8).toNat = 160 := rfl
    have h0 : op ≠ 0 := by
      intro e
      have : op.toNat = 0 := by rw [e]; rfl
      simp only at h1
      omega
    have h160 : ¬ 160 ≤ op := by
      intro e
      have := UInt8.le_iff_toNat_le.mp e
      simp only at h2
      omega
    simp only [encModePairs, List.map_cons, List.flatten_cons] at ih' ⊢
    rw [List.append_assoc, hx]
    have hb : UInt32.ofNat (beVal [a, b, c, d]) = x := by rw [← hx, beVal_encU32]
    unfold decodeModes
    simp only [List.cons_append, List.nil_append, ite_neg' h0, ite_neg' h160, ih', hb]

/-- The modes a sender may send are the readings that stop at their end:
right after `TTY_OP_END`, or at an undefined opcode. -/
theorem sendValid_iff (X : Bytes) :
    ModesSendValid X ↔ ∃ l e, decodeModes X = .ok (l, e) ∧
      ((∃ op after, e = .undefinedOpcode op after) ∨ e = .ttyOpEnd []) := by
  constructor
  · rintro ⟨l, hl, hx | ⟨op, rest, hop, hx⟩⟩
    · refine ⟨l ++ [], .ttyOpEnd [], ?_, Or.inr rfl⟩
      rw [hx, encModes]
      exact dec_pairs l hl [0] [] _ (by simp [decodeModes])
    · refine ⟨l ++ [], .undefinedOpcode op rest, ?_, Or.inl ⟨op, rest, rfl⟩⟩
      rw [hx]
      refine dec_pairs l hl (op :: rest) [] _ ?_
      have h0 : op ≠ 0 := by intro e; rw [e] at hop; exact absurd hop (by decide)
      unfold decodeModes
      rw [ite_neg' h0, ite_pos' hop]
  · rintro ⟨l, e, hd, he⟩
    obtain ⟨hl, hs, hx⟩ := dec_inv X l e hd
    refine ⟨l, hl, ?_⟩
    rcases he with ⟨op, after, rfl⟩ | rfl
    · exact Or.inr ⟨op, after, hs, hx⟩
    · exact Or.inl hx

theorem dec_short (op : UInt8) (r : Bytes) (h0 : op ≠ 0) (h160 : ¬ 160 ≤ op) (hr : r.length < 4) :
    decodeModes (op :: r) = .error .truncated := by
  unfold decodeModes
  rw [ite_neg' h0, ite_neg' h160]
  match r, hr with
  | [], _ => rfl
  | [_], _ => rfl
  | [_, _], _ => rfl
  | [_, _, _], _ => rfl

/-! ## The code side -/

theorem fixed_mode_spec (source : Slice U8) (a : Usize) :
    ssh.fixed ssh_connection.TerminalMode.Insts.Fictionet_pzFromBytes source a ⦃ r =>
      FixedRead ssh_connection.TerminalMode.bytes 5 source a r ⦄ :=
  fixed_spec ssh_connection.TerminalMode.Insts.Fictionet_pzFromBytes 5#usize
    ssh_connection.TerminalMode.ofBytes ssh_connection.TerminalMode.bytes
    (fun s => ssh_connection.TerminalMode.read_from_prefix_eq s)
    (by simp only [ssh_connection.TerminalMode.Insts.Fictionet_pzFromBytes,
      ssh_connection.TerminalMode.Insts.Fictionet_pzFromBytes.SIZE])
    ssh_connection.TerminalMode.read_write source a

theorem cut_eq {e : ssh.Error} (h : e = ssh.CUT) : e = .Shape .Cut := by
  rw [h]
  unfold ssh.CUT
  rfl

/-- Where a reading of modes from an offset ends, in octets of the whole. -/
def EndAt (len : Nat) : ModesEnd → Nat → Prop
  | .ttyOpEnd after, n => n + after.length = len
  | .undefinedOpcode _ _, n => n = len

/-- What `check_modes` gives on the octets `X` from an offset. -/
def ModesPost (X : Bytes) (len : Nat) : core.result.Result Usize ssh.Error → Prop
  | .Ok n => ∃ l e, decodeModes X = .ok (l, e) ∧ EndAt len e n.val
  | .Err e => e = .Shape .Cut ∧ decodeModes X = .error .truncated

theorem oct_le (b : U8) : (160 ≤ oct b) ↔ 160 ≤ b.val := by
  rw [UInt8.le_iff_toNat_le, oct_toNat]
  rfl

theorem check_modes_loop_spec (data : Slice U8) (a : Usize) (ha : a.val ≤ data.length) :
    ssh_connection.check_modes_loop data a ⦃ r =>
      ModesPost ((octs data.val).drop a.val) data.length r ⦄ := by
  have hdl : data.val.length = data.length := rfl
  have hol : (octs data.val).length = data.length := by simp [octs_length, Slice.length]
  generalize hk : data.length - a.val = k
  induction k using Nat.strong_induction_on generalizing a with
  | _ k ih =>
  rw [ssh_connection.check_modes_loop]
  apply WP.spec_bind (byte_spec data a)
  intro r h
  rcases r with ⟨op, nx⟩ | e <;> simp only [ByteRead] at h
  · obtain ⟨hn, hnl, hd⟩ := h
    tryok
    simp only [uncurry_apply_pair]
    by_cases h0 : op = 0#u8
    · rw [ite_pos' h0, WP.spec_ok]
      refine ⟨[], .ttyOpEnd ((octs data.val).drop nx.val), ?_, ?_⟩
      · rw [hd]
        have : oct op = 0 := by rw [h0]; rfl
        unfold decodeModes
        rw [ite_pos' this]
      · show nx.val + ((octs data.val).drop nx.val).length = data.length
        rw [List.length_drop]
        omega
    · rw [ite_neg' h0]
      have h0' : oct op ≠ 0 := fun e => h0 ((oct_eq_iff op 0#u8).mp e)
      by_cases h160 : op ≥ 160#u8
      · rw [ite_pos' h160]
        simp only [WP.spec_ok]
        refine ⟨[], .undefinedOpcode (oct op) ((octs data.val).drop nx.val), ?_, rfl⟩
        rw [hd]
        have : 160 ≤ oct op := (oct_le op).mpr (by scalar_tac)
        unfold decodeModes
        rw [ite_neg' h0', ite_pos' this]
      · rw [ite_neg' h160]
        have h160' : ¬ 160 ≤ oct op := fun e => h160 (by have := (oct_le op).mp e; scalar_tac)
        apply WP.spec_bind (fixed_mode_spec data a)
        intro r h
        rcases r with ⟨v, af⟩ | e <;> simp only [FixedRead] at h
        · obtain ⟨haf, haf5, -⟩ := h
          tryok
          apply WP.spec_mono (ih (data.length - af.val) (by omega) af (by omega) rfl)
          intro r hr
          have hd4 := drop_cons4 data.val nx.val (by omega)
          rw [show af.val = nx.val + 4 by omega] at hr
          rw [hd, hd4]
          rcases r with n | e <;> simp only [ModesPost] at hr ⊢
          · obtain ⟨l, e, hdec, hend⟩ := hr
            refine ⟨?l, e, ?h, hend⟩
            case h =>
            unfold decodeModes
            rw [ite_neg' h0', ite_neg' h160']
            simp only [List.cons_append, List.nil_append]
            rw [hdec]
          · obtain ⟨he, hdec⟩ := hr
            refine ⟨he, ?_⟩
            unfold decodeModes
            rw [ite_neg' h0', ite_neg' h160']
            simp only [List.cons_append, List.nil_append]
            rw [hdec]
        · obtain ⟨he, hlt⟩ := h
          tryerr
          simp only [ModesPost]
          refine ⟨cut_eq he, ?_⟩
          rw [hd]
          exact dec_short _ _ h0' h160' (by rw [List.length_drop]; omega)
  · obtain ⟨he, hle⟩ := h
    tryerr
    simp only [ModesPost]
    refine ⟨cut_eq he, ?_⟩
    rw [List.drop_eq_nil_of_le (by omega)]
    rfl

/-- The terminal modes check against RFC 4254 section 8: `check_modes`
accepts exactly the octets `decodeModes` reads, and returns where the
reading ends (after `TTY_OP_END`, or the end of the octets after an
undefined opcode); it returns the end of the octets exactly when they are
modes a sender may send (`ModesSendValid`); and it refuses the rest with
`Shape(Cut)`, the octets `decodeModes` finds cut short. -/
theorem check_modes_rfc (data : Slice U8) :
    ssh_connection.check_modes data ⦃ r =>
      (∀ n, r = .Ok n →
        (∃ l e, Ssh.decodeModes (data.val.map (fun b => UInt8.ofBitVec b.bv)) = .ok (l, e) ∧
          match e with
          | .ttyOpEnd after => n.val + after.length = data.length
          | .undefinedOpcode _ _ => n.val = data.length) ∧
        (n.val = data.length ↔ Ssh.ModesSendValid (data.val.map (fun b => UInt8.ofBitVec b.bv)))) ∧
      (∀ e, r = .Err e → e = .Shape .Cut ∧
        Ssh.decodeModes (data.val.map (fun b => UInt8.ofBitVec b.bv)) = .error .truncated) ⦄ := by
  unfold ssh_connection.check_modes
  apply WP.spec_mono (check_modes_loop_spec data 0#usize (by simp))
  intro r hr
  have h0 : (0#usize : Usize).val = 0 := rfl
  rw [h0, List.drop_zero] at hr
  rcases r with n | e <;> simp only [ModesPost] at hr
  · obtain ⟨l, e, hdec, hend⟩ := hr
    refine ⟨fun n' hn' => ?_, fun e' he' => by cases he'⟩
    cases hn'
    refine ⟨⟨l, e, hdec, ?_⟩, ?_⟩
    · cases e <;> exact hend
    · change n.val = data.length ↔ ModesSendValid (octs data.val)
      rw [sendValid_iff]
      constructor
      · intro hn
        refine ⟨l, e, hdec, ?_⟩
        cases e with
        | ttyOpEnd after =>
          right
          simp only [EndAt] at hend
          have : after.length = 0 := by omega
          rw [List.eq_nil_of_length_eq_zero this]
        | undefinedOpcode op after => exact Or.inl ⟨op, after, rfl⟩
      · rintro ⟨l', e', hdec', he'⟩
        rw [hdec] at hdec'
        cases hdec'
        rcases he' with ⟨op, after, rfl⟩ | rfl
        · exact hend
        · simpa [EndAt] using hend
  · refine ⟨?_, ?_⟩
    · intro n' hn'
      cases hn'
    · intro e' he'
      cases he'
      exact hr

end SshModes
