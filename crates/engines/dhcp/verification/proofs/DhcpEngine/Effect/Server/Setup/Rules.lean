import FictionetEngineDhcp.Groups.server_setup_Settings_rules
import DhcpEngine.Lemmas.Server.CfgOk
import DhcpEngine.Lemmas.Server.Lib
import DhcpEngine.Effect.Builder.Checks
import DhcpEngine.Effect.Returns.Milliseconds

/-! # `Settings::rules`, the one place proofs read it

`rules` is the settings that are no lists, in the units the server counts in (`rules_ok`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect
open DhcpEffect (Lasts span_carried_ok whole_seconds_ok try_ok)
open DhcpServerReplyCfg (LeaseOk)

set_option autoImplicit false

namespace DhcpServerSetup

/-- A text of the settings that a message can carry. -/
structure Text (x : Slice U8) (most : Nat) : Prop where
  short : x.val.length ≤ most
  text : ∀ c ∈ x.val, c ≠ 0#u8

/-- The rules `r` are those of the settings `s`. -/
structure RulesOf (s : server.setup.Settings) (r : server.config.Rules) : Prop where
  recognized : server.setup.codes s.recognized = ok r.recognized
  host : r.host = s.host
  default_lease : Lasts s.default_lease r.default_lease
  maximum_lease : Lasts s.maximum_lease r.maximum_lease
  default_ok : LeaseOk r.default_lease
  maximum_ok : LeaseOk r.maximum_lease
  order : dur_le r.default_lease r.maximum_lease = ok true
  offer_hold : r.offer_hold_ms.val ≤ 2 ^ 62 ∧ r.offer_hold_ms.val =
    s.offer_hold.seconds.val * 1000 + (s.offer_hold.nanoseconds.val + 999999) / 1000000
  probation : r.decline_probation_s.map (·.val) = s.decline_probation.map fun t =>
    t.seconds.val + if t.nanoseconds.val = 0 then 0 else 1
  probation_most : ∀ n, r.decline_probation_s = some n → n.val < 2 ^ 32
  unicasts : r.unicasts_unconfigured = s.unicasts_unconfigured
  client_id_bytes : r.client_id_bytes = s.client_id_bytes
  client_id_most : r.client_id_bytes.val ≤ 255
  keepalive : 7200 ≤ r.host.keepalive_interval_seconds.val
  several : r.several_vendor_items = s.several_vendor_items
  server_name : Text s.server_name 63
  name_start : r.server_name.start.val = 0
  name_length : r.server_name.length.val = s.server_name.val.length
  boot_file : Text s.boot_file 127
  file_start : r.boot_file.start.val = s.server_name.val.length
  file_length : r.boot_file.length.val = s.boot_file.val.length

theorem given_ok {lease : Option setup.TimeSpan} {d : Duration}
    (run : server.setup.given lease = ok (.Ok d)) : Lasts lease d ∧ LeaseOk d := by
  cases lease with
  | none =>
    obtain rfl := by simpa [server.setup.given] using run
    exact ⟨trivial, trivial⟩
  | some span =>
    obtain ⟨r, carried, run⟩ := bind_ok_iff.1 run
    cases r with
    | Err e => simp at run
    | Ok d' =>
      cases d' with
      | Infinity => exact (span_carried_ok carried).elim
      | Seconds n =>
        dsimp only at run
        split at run
        · simp at run
        next some_ =>
        obtain rfl := by simpa using run
        have told := span_carried_ok carried
        exact ⟨told, Nat.pos_of_ne_zero fun h => some_ (UScalar.eq_of_val_eq h), told.2⟩

theorem probation_ok {wait : Option setup.TimeSpan} {n : Option U64}
    (run : server.setup.probation wait = ok (.Ok n)) :
    n.map (·.val) = wait.map (fun t =>
      t.seconds.val + if t.nanoseconds.val = 0 then 0 else 1) ∧
      ∀ m, n = some m → m.val < 2 ^ 32 := by
  unfold server.setup.probation at run
  cases wait with
  | none =>
    obtain rfl := by simpa using run
    exact ⟨rfl, nofun⟩
  | some wait =>
    obtain ⟨o, whole, run⟩ := bind_ok_iff.1 run
    cases o with
    | none => simp at run
    | some seconds =>
      obtain rfl := by simpa [lift] using run
      have value : (UScalar.cast .U64 seconds).val = seconds.val := U32.cast_U64_val_eq seconds
      refine ⟨by simp [value, whole_seconds_ok whole], ?_⟩
      rintro _ ⟨⟩
      rw [value]
      have := seconds.hBounds
      simpa using this

private theorem text_loop_ok (x : Slice U8) (n : Nat) :
    ∀ {i : Usize}, x.val.length - i.val = n → server.setup.text_loop x i = ok (.Ok ()) →
      ∀ c ∈ x.val.drop i.val, c ≠ 0#u8 := by
  induction n with
  | zero =>
    intro i size _ c mem
    rw [List.drop_eq_nil_of_le (by omega)] at mem
    cases mem
  | succ n ih =>
    intro i size run
    have hi : i.val < x.val.length := by omega
    rw [server.setup.text_loop, ite_eq_left ((len_lt x i).2 hi), index_ok x i hi, bind_ok] at run
    split at run
    · simp at run
    next some_ =>
    obtain ⟨j, step, run⟩ := bind_ok_iff.1 run
    obtain ⟨_, step', next_⟩ := next i (by have := x.property; omega)
    cases ok_inj (step.symm.trans step')
    rw [List.drop_eq_getElem_cons hi, ← next_]
    exact List.forall_mem_cons.2 ⟨some_, ih (by omega) run⟩

theorem text_ok {x : Slice U8} {most : Usize} (run : server.setup.text x most = ok (.Ok ())) :
    Text x most.val := by
  unfold server.setup.text at run
  dsimp only at run
  split at run
  · simp at run
  next short =>
  refine ⟨?_, text_loop_ok x _ rfl run⟩
  have : ¬ most.val < x.len.val := short
  rw [Slice.len_val] at this
  exact Nat.le_of_not_lt this

/-- The effect lemma of `Settings::rules`. -/
theorem rules_ok {s : server.setup.Settings} {r : server.config.Rules}
    (run : server.setup.Settings.rules s = ok (.Ok r)) : RulesOf s r := by
  unfold server.setup.Settings.rules at run
  obtain ⟨most, -, run⟩ := bind_ok_iff.1 run
  obtain ⟨r1, default_, run⟩ := bind_ok_iff.1 run
  cases r1 with
  | Err e => simp at run
  | Ok lease =>
  obtain ⟨r1, maximum_, run⟩ := bind_ok_iff.1 run
  cases r1 with
  | Err e => simp at run
  | Ok lease1 =>
  obtain ⟨b, order, run⟩ := bind_ok_iff.1 run
  cases b with
  | false => simp at run
  | true =>
  simp only [↓reduceIte] at run
  obtain ⟨o, hold, run⟩ := bind_ok_iff.1 run
  cases o with
  | none =>
    obtain ⟨a, -, run⟩ := bind_ok_iff.1 run
    obtain ⟨b, -, run⟩ := bind_ok_iff.1 run
    simp at run
  | some hold_ms =>
  obtain ⟨wait, probation_, run⟩ := try_ok run
  dsimp only at run
  split at run
  · simp at run
  next bytes =>
  split at run
  · simp at run
  next keepalive =>
  obtain ⟨r1, sname, run⟩ := bind_ok_iff.1 run
  cases r1 with
  | Err e => simp at run
  | Ok u =>
  obtain ⟨r1, file, run⟩ := bind_ok_iff.1 run
  cases r1 with
  | Err e => simp at run
  | Ok u =>
  obtain ⟨codes, recognized, run⟩ := bind_ok_iff.1 run
  obtain ⟨boot, -, run⟩ := bind_ok_iff.1 run
  obtain rfl := by simpa using run
  have sname := text_ok sname
  have file := text_ok file
  simp only [server.setup.SERVER_NAME_MOST, server.setup.BOOT_FILE_MOST,
    UScalar.ofNatCore_val_eq] at sname file
  have bytes : ¬ server.setup.CLIENT_ID_MOST.val < s.client_id_bytes.val := bytes
  have keepalive : ¬ s.host.keepalive_interval_seconds.val < builder.KEEPALIVE_LEAST_S.val :=
    keepalive
  simp only [server.setup.CLIENT_ID_MOST, builder.KEEPALIVE_LEAST_S,
    UScalar.ofNatCore_val_eq] at bytes keepalive
  exact {
    recognized, order
    host := rfl
    default_lease := (given_ok default_).1
    maximum_lease := (given_ok maximum_).1
    default_ok := (given_ok default_).2
    maximum_ok := (given_ok maximum_).2
    offer_hold := DhcpEffect.milliseconds_ok hold
    probation := (probation_ok probation_).1
    probation_most := (probation_ok probation_).2
    unicasts := rfl
    client_id_bytes := rfl
    client_id_most := by dsimp only; omega
    keepalive := by dsimp only; omega
    several := rfl
    server_name := sname
    name_start := rfl
    name_length := Slice.len_val _
    boot_file := file
    file_start := Slice.len_val _
    file_length := Slice.len_val _ }

end DhcpServerSetup
