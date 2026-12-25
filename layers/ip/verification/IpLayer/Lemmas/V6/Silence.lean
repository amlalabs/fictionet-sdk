import IpLayer.Lemmas.V6.Base.WalkChainEqWalkAux
import IpLayer.Lemmas.V6.Base.WalkErrors

/-! # What the decoder's answer says of the packet at this host

A packet the decoder refuses reaches no upper layer, and at a Fragment header only some errors are left. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

variable (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)

/-- A packet whose Hop-by-Hop header should carry its Payload Length and does not: the RFC walk ends in
an error or a discard. -/
theorem walk_of_missing_jumbo (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128) (b : Bytes)
    (hmj : v6PayloadLength b = 0 ∧ v6NextHeader b = nhHopByHop ∧ v6ValidJumboField b = none) :
    let wk := walkFrom (hostOf c e4 e6 g4 g6) b (limit6 b) (byteAt b 6) 40 6 true
    (∀ pr pos, wk ≠ .upper pr pos) ∧ ∀ pos field, wk ≠ .fragment pos field := by
  constructor <;> intro x y hwf_u
  all_goals
    have hwalk_u := hwf_u
    unfold walkFrom at hwalk_u; rw [walk] at hwalk_u
    have hnh0 : byteAt b 6 = 0 := hmj.2.1
    have hmj_t : (true && (byteAt b 6 == 0) && (v6PayloadLength b == 0) &&
        (validJumbo6 b).isNone) = true := by
      simp only [hnh0, hmj.1, validJumbo6, hmj.2.2, Option.map_none, Option.isNone_none, beq_self_eq_true, Bool.and_self]
    have hne59 : ¬ (byteAt b 6 = 59) := by omega
    have hne0f : ¬ (byteAt b 6 = 0 ∧ true = false) := by intro ⟨_, h⟩; cases h
    have hne44 : ¬ (byteAt b 6 = 44) := by omega
    have hisext : byteAt b 6 = 0 ∨ byteAt b 6 = 60 ∨ byteAt b 6 = 43 := Or.inl hnh0
    have hne43 : ¬ (byteAt b 6 = 43) := by omega
    rw [v6_if_f hne59, v6_if_f hne0f, v6_if_f hne44, v6_if_t hisext, hmj_t] at hwalk_u
    dsimp only at hwalk_u; rw [v6_if_t rfl] at hwalk_u
    by_cases h48 : b.length < 40 + (8 + 8 * byteAt b (40 + 1))
    · rw [v6_if_t h48] at hwalk_u; split at hwalk_u <;> cases hwalk_u
    · rw [v6_if_f h48, v6_if_f hne43] at hwalk_u
      cases ho : options (hostOf c e4 e6 g4 g6) b (multicast6 (destination6 b))
          (byteAt b 6 == 0) (8 + 8 * byteAt b (40 + 1) - 2) (40 + 2)
          (40 + (8 + 8 * byteAt b (40 + 1))) <;>
        (rw [ho] at hwalk_u; cases hwalk_u)

/-- An accepted packet of zero Payload Length has its Jumbo Payload option. -/
theorem accepted6_jumbo {b : Bytes} {pr pos : Nat}
    (walked : walkFrom (hostOf c e4 e6 g4 g6) b (limit6 b) (byteAt b 6) 40 6 true = .upper pr pos) :
    ¬ (v6PayloadLength b = 0 ∧ v6NextHeader b = nhHopByHop ∧ v6ValidJumboField b = none) :=
  fun missing => (walk_of_missing_jumbo c e4 e6 g4 g6 b missing).1 pr pos walked

/-- A well-formed packet whose walk reaches an upper layer or a Fragment header keeps the receive option limits. -/
private theorem within_of_reached {b : Bytes} (well : WellFormed6 b)
    (reached : Reached (walkFrom (hostOf c e4 e6 g4 g6) b (limit6 b) (byteAt b 6) 40 6 true)) :
    ipv6OptionLimitAt Ipv6Walk.C 8 b = none := by
  cases limit : ipv6OptionLimitAt Ipv6Walk.C 8 b with
  | none => rfl
  | some _ => exact (walkFrom_not_reached_of_optionLimit c e4 e6 g4 g6 b well.2.2 well.1 well.2.1 limit reached).elim

/-- A packet the decoder refuses reaches no upper layer. -/
theorem refused_not_walked (b : Bytes) (well : WellFormed6 b) (refusal : fictionet_proto_ip.ipv6.Error)
    (has : match refusal with
      | .OptionLimit q => ipv6OptionLimitAt Ipv6Walk.C 8 b = some q.val
      | _ => match Ipv6Walk.spec6 refusal with | some err => Ipv6HasError Ipv6Walk.C b err | none => False)
    (pr pos : Nat) : walkFrom (hostOf c e4 e6 g4 g6) b (limit6 b) (byteAt b 6) 40 6 true ≠ .upper pr pos := by
  intro walked
  obtain ⟨long, version, whole⟩ := well
  have within := within_of_reached c e4 e6 g4 g6 ⟨long, version, whole⟩ (by rw [walked]; trivial)
  obtain ⟨err, spec, has⟩ : ∃ err, Ipv6Walk.spec6 refusal = some err ∧ Ipv6HasError Ipv6Walk.C b err := by
    cases refusal with
    | OptionLimit q => simp [within] at has
    | _ => exact ⟨_, rfl, has⟩
  have whole' : 40 + v6PacketPayloadLength b ≤ b.length := whole
  have agree := walkChain_to_walkFrom c e4 e6 g4 g6 b whole (accepted6_jumbo c e4 e6 g4 g6 walked) long version within
  have not_upper := refused_not_upper has
    (by cases refusal <;> cases spec <;> first | exact .inl rfl | exact .inr rfl)
    (by intro same; rw [same] at has; rcases has with short | ⟨-, -, short⟩ <;> omega)
    (by intro same; rw [same] at has; exact has.2 version)
  cases ends : (ipv6Walk Ipv6Walk.C b).result with
  | error es => exact agree.error es ends pr pos walked
  | ok tail =>
    cases tail with
    | upper pr' at_ => exact not_upper pr' at_ ends
    | ipsec pr' at_ => obtain ⟨_, other⟩ := agree.ipsec pr' at_ ends; rw [walked] at other; cases other
    | noNext at_ => have other := agree.no_next at_ ends; rw [walked] at other; cases other
    | fragmentData at_ => obtain ⟨_, _, other⟩ := agree.fragment at_ ends; rw [walked] at other; cases other

/-- So no upper layer takes it. -/
theorem reasm_not_acc_of_decode_err (b : Bytes) (refusal : fictionet_proto_ip.ipv6.Error)
    (has : match refusal with
      | .OptionLimit q => ipv6OptionLimitAt Ipv6Walk.C 8 b = some q.val
      | _ => match Ipv6Walk.spec6 refusal with | some err => Ipv6HasError Ipv6Walk.C b err | none => False)
    (pr pos : Nat) : ¬ Accepted6 (hostOf c e4 e6 g4 g6) b pr pos :=
  fun taken => refused_not_walked c e4 e6 g4 g6 b taken.1 refusal has pr pos taken.2.2

/-- The errors of a packet whose walk ends at a Fragment header. -/
theorem fragment_error_of_decode (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (b : Bytes) (e : Ipv6Error) (herr : Ipv6HasError Ipv6Walk.C b e) (well : WellFormed6 b) {pos field : Nat}
    (hw : walkFrom (hostOf c e4 e6 g4 g6) b (limit6 b) (byteAt b 6) 40 6 true = .fragment pos field) : FragmentError e := by
  have within := within_of_reached c e4 e6 g4 g6 well (by rw [hw]; trivial)
  obtain ⟨h40, hv6, hfit⟩ := well
  have hno_mj : ¬ (v6PayloadLength b = 0 ∧ v6NextHeader b = nhHopByHop ∧ v6ValidJumboField b = none) :=
    fun hmj => (walk_of_missing_jumbo c e4 e6 g4 g6 b hmj).2 _ _ hw
  have errors := (walkChain_to_walkFrom c e4 e6 g4 g6 b hfit hno_mj h40 hv6 within).fragment_error pos field hw
  have rest : v6EarlyHbhError Ipv6Walk.C b = some e ∨
      (b.length ≥ 40 + v6PacketPayloadLength b ∧ (e ∈ (ipv6Walk Ipv6Walk.C b).soft ∨
        ∃ es, (ipv6Walk Ipv6Walk.C b).result = .error es ∧ e ∈ es)) := by
    have hfit' : 40 + v6PacketPayloadLength b ≤ b.length := hfit
    cases e with
    | truncated => exfalso; unfold Ipv6HasError at herr; rcases herr with hlt | ⟨_, _, hlt⟩ <;> omega
    | badVersion => exfalso; unfold Ipv6HasError at herr; exact herr.2 hv6
    | _ => exact herr.2.2
  rcases rest with early | ⟨_, found⟩
  · unfold v6EarlyHbhError at early
    by_cases hc : v6PayloadLength b = 0 ∧ v6NextHeader b = nhHopByHop ∧ b.length ≥ 48 + 8 * byteAt b 41
    · rw [v6_if_t hc] at early
      unfold ipv6Walk at errors; rw [v6_if_f hno_mj, hc.2.1, hc.1] at errors
      unfold walkChain at errors
      have hne59 : ¬ (nhHopByHop = nhNoNext) := by decide
      have hne0f : ¬ (nhHopByHop = nhHopByHop ∧ ¬ true = true) := by decide
      have hisext : nhHopByHop = nhHopByHop ∨ nhHopByHop = nhDestination ∨ nhHopByHop = nhRouting := Or.inl rfl
      have hne43 : ¬ (nhHopByHop = nhRouting) := by decide
      rw [v6_if_f hne59, v6_if_f hne0f, v6_if_t hisext] at errors
      by_cases hl2 : (v6Payload b).length < 2
      · rw [v6_if_t hl2] at errors
        exact (errors (.extOverrun 6) (.inr ⟨_, rfl, List.mem_singleton.mpr rfl⟩)).elim
      · rw [v6_if_f hl2] at errors
        by_cases hfit8 : 8 + 8 * byteAt (v6Payload b) 1 ≤ (v6Payload b).length
        · simp only [hfit8, ↓reduceDIte] at errors; rw [v6_if_f hne43] at errors
          have hb41 : byteAt (v6Payload b) 1 = byteAt b 41 := by
            unfold v6Payload slice byteAt
            rw [List.getElem?_take_of_lt (by unfold v6Payload slice at hl2; rw [List.length_take, List.length_drop] at hl2; omega),
                List.getElem?_drop]
          have hsl42 : slice (v6Payload b) 2 (8 + 8 * byteAt (v6Payload b) 1 - 2) = slice b 42 (6 + 8 * byteAt b 41) := by
            rw [hb41]; unfold v6Payload slice
            rw [List.drop_take, List.take_take, List.drop_drop]
            have hle8 : 8 + 8 * byteAt b 41 ≤ v6PacketPayloadLength b := by
              rw [hb41] at hfit8; unfold v6Payload slice at hfit8; rw [List.length_take, List.length_drop] at hfit8; omega
            congr 1; omega
          rw [hsl42, show decide True = true from rfl, show (40 : Nat) + 2 = 42 from rfl, early] at errors
          exact errors e (.inr ⟨_, rfl, List.mem_singleton.mpr rfl⟩)
        · simp only [hfit8, ↓reduceDIte] at errors
          exact (errors (.extOverrun 41) (.inr ⟨_, rfl, List.mem_singleton.mpr rfl⟩)).elim
    · rw [v6_if_f hc] at early; cases early
  · exact errors e found

end IpLayerV6
