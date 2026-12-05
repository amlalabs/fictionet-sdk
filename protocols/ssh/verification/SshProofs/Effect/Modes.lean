import SshProofs.Lemmas.Readers

/-! # Effect lemmas for terminal modes (`check_modes_loop`, `check_modes`) -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

open Aeneas Aeneas.Std Result
open fictionet_proto_ssh

namespace SshModes

open Ssh Ssh.WireProps SshPacket SshCodec SshReaders

theorem dec_short (op : UInt8) (r : Bytes) (h0 : op ≠ 0) (h160 : ¬ 160 ≤ op) (hr : r.length < 4) :
    decodeModes (op :: r) = .error .truncated := by
  unfold decodeModes
  rw [ite_neg' h0, ite_neg' h160]
  match r, hr with
  | [], _ => rfl
  | [_], _ => rfl
  | [_, _], _ => rfl
  | [_, _, _], _ => rfl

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

theorem check_modes_spec (data : Slice U8) :
    ssh_connection.check_modes data ⦃ r => ModesPost (octs data.val) data.length r ⦄ := by
  unfold ssh_connection.check_modes
  apply WP.spec_mono (check_modes_loop_spec data 0#usize (by simp))
  intro r hr
  have h0 : (0#usize : Usize).val = 0 := rfl
  rwa [h0, List.drop_zero] at hr

end SshModes
