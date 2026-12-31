import FictionetEngineDhcp.Groups.server_setup_Settings_rules
import DhcpEngine.Effect.Server.Setup.Codes
import DhcpEngine.Effect.Returns.Waits
import DhcpEngine.Effect.Values.DurLe
import DhcpEngine.Lemmas.Server.Answers

/-! # `Settings::rules` returns -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect
open DhcpReturns (milliseconds_returns seconds_returns span_carried_returns most_returns)

set_option autoImplicit false

namespace DhcpServerSetup

private theorem add_returns (r : Codes) (code : U8) : ∃ r', Codes.add r code = ok r' := by
  obtain ⟨word, div, word_⟩ := UScalar.div_spec code (y := 64#u8) (by simp)
  obtain ⟨bit, rem, bit_⟩ := ok_of_spec (UScalar.rem_spec code (y := 64#u8) (by simp))
  simp only [UScalar.ofNatCore_val_eq] at word_ bit_
  have few := code.hBounds
  simp only [UScalarTy.numBits] at few
  obtain ⟨mask, shift, -⟩ := ok_of_spec
    (U64.ShiftLeft_spec 1#u64 (UScalar.cast .U32 bit) (by rw [U8.cast_U32_val_eq]; omega))
  have inside : (UScalar.cast .Usize word).val < r.val.length := by
    rw [U8.cast_Usize_val_eq]
    simp
    omega
  simp only [Codes.add, div, rem, shift, lift, bind_ok,
    DhcpEncode.array_idx r (UScalar.cast .Usize word) (by simpa using inside), Array.update,
      Array.getElem?_Usize_eq,
    List.getElem?_eq_getElem inside]
  exact ⟨_, rfl⟩

private theorem codes_returns (list : Slice U8) : ∃ r, server.setup.codes list = ok r ∧ True := by
  refine loop_returns list.property (fun _ _ => True)
    (fun i codes => server.setup.codes_loop list codes i) ?_ ?_ (Nat.zero_le _) trivial
  · intro i z codes inside next_ _
    obtain ⟨codes', add⟩ := add_returns codes list.val[i.val]
    refine .inr ⟨codes', ?_, trivial⟩
    rw [server.setup.codes_loop]
    simp only [(len_lt list i).2 inside, ↓reduceIte, index_ok list i inside, bind_ok, add, next_]
  · intro i codes done _
    rw [server.setup.codes_loop, ite_eq_right (by rw [len_lt]; omega)]
    exact ⟨_, rfl, trivial⟩

private theorem text_returns (x : Slice U8) (most : Usize) :
    ∃ r, server.setup.text x most = ok r := by
  have loop : ∃ r, server.setup.text_loop x 0#usize = ok r ∧ True := by
    refine loop_returns x.property (fun _ (_ : Unit) => True)
      (fun i _ => server.setup.text_loop x i) ?_ ?_ (Nat.zero_le _) (s := ()) trivial
    · intro i z _ inside next_ _
      rw [server.setup.text_loop]
      simp only [(len_lt x i).2 inside, ↓reduceIte, index_ok x i inside, bind_ok, next_]
      split
      · exact .inl ⟨_, rfl, trivial⟩
      · exact .inr ⟨(), rfl, trivial⟩
    · intro i _ done _
      rw [server.setup.text_loop, ite_eq_right (by rw [len_lt]; omega)]
      exact ⟨_, rfl, trivial⟩
  unfold server.setup.text
  dsimp only
  split
  · exact ⟨_, rfl⟩
  · exact loop.imp fun _ is_ => is_.1

private theorem given_returns (lease : Option setup.TimeSpan) :
    ∃ r, server.setup.given lease = ok r := by
  cases lease with
  | none => exact ⟨_, rfl⟩
  | some span =>
    obtain ⟨r, carried⟩ := span_carried_returns span
    simp only [server.setup.given, carried, bind_ok]
    repeat' split
    all_goals exact ⟨_, rfl⟩

private theorem probation_answers (wait : Option setup.TimeSpan) :
    Answers (server.setup.probation wait) := by
  cases wait with
  | none => exact .ok_ _
  | some wait =>
    obtain ⟨o, seconds⟩ := seconds_returns wait
    cases o <;> simp only [server.setup.probation, seconds, lift, bind_ok]
    · exact .err (by simp)
    · exact .ok_ _

theorem rules_answers (s : server.setup.Settings) : Answers s.rules := by
  obtain ⟨most, longest⟩ := most_returns
  obtain ⟨default_, first⟩ := given_returns s.default_lease
  obtain ⟨maximum, second⟩ := given_returns s.maximum_lease
  obtain ⟨hold, third⟩ := milliseconds_returns s.offer_hold
  obtain ⟨sname, fourth⟩ := text_returns s.server_name server.setup.SERVER_NAME_MOST
  obtain ⟨file, fifth⟩ := text_returns s.boot_file server.setup.BOOT_FILE_MOST
  obtain ⟨codes, sixth, -⟩ := codes_returns s.recognized
  have limit : (4611686018427387904#u64 / 1000#u64 : Result U64) = ok 4611686018427387#u64 := rfl
  simp only [server.setup.Settings.rules, longest, first, bind_ok]
  cases default_ with
  | Err => exact .err (by simp)
  | Ok =>
  simp only [second, bind_ok]
  cases maximum with
  | Err => exact .err (by simp)
  | Ok =>
  simp only [DhcpEffect.dur_le_eq, bind_ok, third]
  split
  · cases hold with
    | none =>
      simp only [DhcpEngineClient.limit_eq, bind_ok, limit]
      exact .err (by simp)
    | some hold =>
    refine Answers.try (probation_answers _) fun wait _ => ?_
    dsimp only
    split
    · exact .err (by simp)
    split
    · exact .err (by simp)
    rw [fourth, bind_ok]
    cases sname with
    | Err => exact .err (by simp)
    | Ok =>
    simp only [fifth, bind_ok]
    cases file with
    | Err => exact .err (by simp)
    | Ok =>
    simp only [sixth, bind_ok, DhcpAddress.to_bits_eq]
    exact .ok_ _
  · exact .err (by simp)

end DhcpServerSetup
