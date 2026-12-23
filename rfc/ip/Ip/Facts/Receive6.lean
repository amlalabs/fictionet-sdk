import Ip.Facts.ReceiveIcmp
import Ip.Spec.Receive6

section

namespace FictionetSpec.Ip
namespace Witness
theorem walkOptions_soft_all (cfg : Ipv6Config) (hopByHop : Bool)
    (headerStart basePayloadLength pos : Nat) (l : Bytes) :
    (walkOptions cfg hopByHop headerStart basePayloadLength pos l).soft.all softOk = true := by
  fun_induction walkOptions cfg hopByHop headerStart basePayloadLength pos l <;>
    simp_all +zetaDelta [softOk, Ipv6Error.mandatory, walkKind, List.all_append]

theorem walkOptions_stop (cfg : Ipv6Config) (hopByHop : Bool)
    (headerStart basePayloadLength pos : Nat) (l : Bytes) :
    ∀ e, (walkOptions cfg hopByHop headerStart basePayloadLength pos l).stop = some e →
      hardOk e = true := by
  fun_induction walkOptions cfg hopByHop headerStart basePayloadLength pos l <;>
    simp_all +zetaDelta [hardOk, walkKind, Ipv6Error.mandatory]

theorem walkChain_props (cfg : Ipv6Config) (pl nh nhPos : Nat) (fromIpv6Header : Bool)
    (pos : Nat) (l : Bytes) (basePayloadLength : Nat) :
    (walkChain cfg pl nh nhPos fromIpv6Header pos l basePayloadLength).soft.all softOk = true ∧
    ∀ es, (walkChain cfg pl nh nhPos fromIpv6Header pos l basePayloadLength).result = .error es →
      es ≠ [] ∧ es.all hardOk = true := by
  fun_induction walkChain cfg pl nh nhPos fromIpv6Header pos l basePayloadLength <;>
    simp_all +zetaDelta [softOk, hardOk, Ipv6Error.mandatory, walkKind, List.all_append,
      walkOptions_soft_all]
  · have := walkOptions_stop _ _ _ _ _ _ _ (by assumption)
    simp only [hardOk, Bool.and_eq_true] at this
    unfold Ipv6Error.mandatory walkKind at this
    exact this
  · intro x hx
    rcases hx with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨rfl, rfl⟩

theorem ipv6Walk_props (cfg : Ipv6Config) (b : Bytes) :
    (ipv6Walk cfg b).soft.all softOk = true ∧
    ∀ es, (ipv6Walk cfg b).result = .error es → es ≠ [] ∧ es.all hardOk = true := by
  unfold ipv6Walk
  split
  · split
    · exact ⟨rfl, fun es h => by cases h; simp [hardOk, walkKind, Ipv6Error.mandatory]⟩
    · split
      · exact ⟨rfl, fun es h => by cases h; simp [hardOk, walkKind, Ipv6Error.mandatory]⟩
      · dsimp only
        split
        · rename_i e stop
          exact ⟨walkOptions_soft_all _ _ _ _ _ _, fun es h => by
            cases h; simp [walkOptions_stop _ _ _ _ _ _ e stop]⟩
        · exact ⟨walkOptions_soft_all _ _ _ _ _ _, fun es h => by
            cases h; simp [hardOk, walkKind, Ipv6Error.mandatory]⟩
  · exact walkChain_props _ _ _ _ _ _ _ _

theorem v6EarlyHbhError_hard {cfg : Ipv6Config} {b : Bytes} {e : Ipv6Error}
    (h : v6EarlyHbhError cfg b = some e) : hardOk e = true := by
  unfold v6EarlyHbhError at h
  split at h
  · exact walkOptions_stop _ _ _ _ _ _ e h
  · cases h

theorem hasError_walk {cfg : Ipv6Config} {b : Bytes} {e : Ipv6Error} (k : walkKind e = true) :
    Ipv6HasError cfg b e ↔
      b.length ≥ 40 ∧ v6Version b = 6 ∧
      (v6EarlyHbhError cfg b = some e ∨
       (b.length ≥ 40 + v6PacketPayloadLength b ∧
        (e ∈ (ipv6Walk cfg b).soft ∨ ∃ es, (ipv6Walk cfg b).result = .error es ∧ e ∈ es))) := by
  cases e <;> simp [walkKind] at k <;> exact Iff.rfl

theorem meaning6_some {cfg : Ipv6Config} {b : Bytes} (len : ¬ b.length < 40)
    (ver : ¬ v6Version b ≠ 6) (pl : ¬ b.length < 40 + v6PacketPayloadLength b)
    {tail : Ipv6Tail} (walked : (ipv6Walk cfg b).result = .ok tail) :
    ∃ p, ipv6Meaning cfg b = some p := by
  unfold ipv6Meaning
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega, by omega⟩), walked]
  exact ⟨_, rfl⟩

/-- The outcomes of `decode6`, with what each one passed. -/
theorem decode6_cases (cfg : Ipv6Config) (b : Bytes) :
    (∃ q, ipv6OptionLimitAt cfg 8 b = some q ∧ decode6 cfg b = .error (.optionLimit q)) ∨
    (ipv6OptionLimitAt cfg 8 b = none ∧ b.length < 40 ∧ decode6 cfg b = .error (.rfc .truncated)) ∨
    (ipv6OptionLimitAt cfg 8 b = none ∧ ¬ b.length < 40 ∧ v6Version b ≠ 6 ∧ decode6 cfg b = .error (.rfc .badVersion)) ∨
    (ipv6OptionLimitAt cfg 8 b = none ∧ ¬ b.length < 40 ∧ ¬ v6Version b ≠ 6 ∧ ∃ e, v6EarlyHbhError cfg b = some e ∧
      decode6 cfg b = .error (.rfc e)) ∨
    (ipv6OptionLimitAt cfg 8 b = none ∧ ¬ b.length < 40 ∧ ¬ v6Version b ≠ 6 ∧ v6EarlyHbhError cfg b = none ∧
      b.length < 40 + v6PacketPayloadLength b ∧ decode6 cfg b = .error (.rfc .truncated)) ∨
    (ipv6OptionLimitAt cfg 8 b = none ∧ ¬ b.length < 40 ∧ ¬ v6Version b ≠ 6 ∧ v6EarlyHbhError cfg b = none ∧
      ¬ b.length < 40 + v6PacketPayloadLength b ∧
      ∃ e es, (ipv6Walk cfg b).result = .error (e :: es) ∧ decode6 cfg b = .error (.rfc e)) ∨
    (ipv6OptionLimitAt cfg 8 b = none ∧ ¬ b.length < 40 ∧ ¬ v6Version b ≠ 6 ∧ v6EarlyHbhError cfg b = none ∧
      ¬ b.length < 40 + v6PacketPayloadLength b ∧
      ∃ tail p, (ipv6Walk cfg b).result = .ok tail ∧ ipv6Meaning cfg b = some p ∧
        decode6 cfg b = .ok p) := by
  unfold decode6
  cases hlim : ipv6OptionLimitAt cfg 8 b with
  | some q => exact Or.inl ⟨q, rfl, rfl⟩
  | none =>
    right
    by_cases h1 : b.length < 40
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]; exact Or.inl ⟨rfl, h1, rfl⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
    by_cases h2 : v6Version b ≠ 6
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]; exact Or.inr (Or.inl ⟨rfl, h1, h2, rfl⟩)
    rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
    cases he : v6EarlyHbhError cfg b with
    | some e => exact Or.inr (Or.inr (Or.inl ⟨rfl, h1, h2, e, rfl, rfl⟩))
    | none =>
      by_cases h3 : b.length < 40 + v6PacketPayloadLength b
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h3)]
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h1, h2, rfl, h3, rfl⟩)))
      rw [ite_eq_right_of_eq_false _ _ (eq_false h3)]
      cases walked : (ipv6Walk cfg b).result with
      | error es =>
        cases es with
        | nil => exact absurd rfl ((ipv6Walk_props cfg b).2 [] walked).1
        | cons e es =>
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h1, h2, rfl, h3, e, es, rfl, rfl⟩))))
      | ok tail =>
        obtain ⟨p, hp⟩ := meaning6_some h1 h2 h3 walked
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h1, h2, rfl, h3, tail, p, rfl, hp, ?_⟩))))
        simp only [hp]

/-- The receiver meets every clause of the IPv6 receive contract, for every
recognition profile. -/
theorem decode6_contract (cfg : Ipv6Config) : Ipv6ReceiverContract cfg (decode6 cfg) where
  rejects_for_real_errors := by
    intro b e h
    rcases decode6_cases cfg b with ⟨q, hlim, hd⟩ | ⟨_, h1, hd⟩ | ⟨_, h1, h2, hd⟩ |
        ⟨_, h1, h2, e', he, hd⟩ | ⟨_, h1, h2, hnone, h3, hd⟩ |
        ⟨_, h1, h2, hnone, h3, e', es, walked, hd⟩ |
        ⟨_, h1, h2, hnone, h3, tail, p, walked, hp, hd⟩ <;>
      rw [hd] at h <;> cases h
    · exact hlim
    · exact Or.inl h1
    · exact ⟨by omega, h2⟩
    · have hk := (Bool.and_eq_true _ _).mp (v6EarlyHbhError_hard he)
      exact (hasError_walk hk.2).mpr ⟨by omega, by omega, Or.inl he⟩
    · exact Or.inr ⟨by omega, hnone, h3⟩
    · have kinds := ((ipv6Walk_props cfg b).2 _ walked).2
      have k : walkKind e' = true := by
        have := List.all_eq_true.mp kinds e' List.mem_cons_self
        simp only [hardOk, Bool.and_eq_true] at this
        exact this.2
      exact (hasError_walk k).mpr ⟨by omega, by omega, Or.inr ⟨by omega, Or.inr ⟨_, walked, List.mem_cons_self⟩⟩⟩
  rejects_when_required := by
    intro b hreq
    rcases decode6_cases cfg b with ⟨q, hlim, hd⟩ | ⟨_, h1, hd⟩ | ⟨_, h1, h2, hd⟩ |
        ⟨_, h1, h2, e', he', hd⟩ | ⟨_, h1, h2, hnone, h3, hd⟩ |
        ⟨_, h1, h2, hnone, h3, e', es, walked, hd⟩ |
        ⟨hlim, h1, h2, hnone, h3, tail, p, walked, hp, hd⟩
    · exact ⟨_, hd⟩
    · exact ⟨_, hd⟩
    · exact ⟨_, hd⟩
    · exact ⟨_, hd⟩
    · exact ⟨_, hd⟩
    · exact ⟨_, hd⟩
    · exfalso
      rcases hreq with ⟨e, he, mandatory⟩ | hne
      · cases ek : walkKind e with
        | false =>
          cases e with
          | truncated => rcases he with l | ⟨_, _, l⟩ <;> omega
          | badVersion => exact h2 he.2
          | _ => cases ek
        | true =>
          obtain ⟨-, -, early | ⟨-, soft | ⟨es, err, -⟩⟩⟩ := (hasError_walk ek).mp he
          · rw [hnone] at early; cases early
          · have ok := List.all_eq_true.mp (ipv6Walk_props cfg b).1 e soft
            simp [softOk, mandatory] at ok
          · rw [walked] at err; cases err
      · exact hne hlim
  accepts_with_meaning := by
    intro b p h
    rcases decode6_cases cfg b with ⟨q, hlim, hd⟩ | ⟨_, h1, hd⟩ | ⟨_, h1, h2, hd⟩ |
        ⟨_, h1, h2, e', he', hd⟩ | ⟨_, h1, h2, hnone, h3, hd⟩ |
        ⟨_, h1, h2, hnone, h3, e', es, walked, hd⟩ |
        ⟨hlim, h1, h2, hnone, h3, tail, p', walked, hp, hd⟩ <;>
      rw [hd] at h <;> cases h
    exact ⟨hp, hlim⟩
  accepts_valid := by
    intro b valid hlim0
    rcases decode6_cases cfg b with ⟨q, hlim, hd⟩ | ⟨_, h1, hd⟩ | ⟨_, h1, h2, hd⟩ |
        ⟨_, h1, h2, e', he', hd⟩ | ⟨_, h1, h2, hnone, h3, hd⟩ |
        ⟨_, h1, h2, hnone, h3, e', es, walked, hd⟩ |
        ⟨_, h1, h2, hnone, h3, tail, p', walked, hp, hd⟩
    · rw [hlim0] at hlim; cases hlim
    · exact absurd (Or.inl h1) (valid .truncated)
    · exact absurd ⟨by omega, h2⟩ (valid .badVersion)
    · have hk := (Bool.and_eq_true _ _).mp (v6EarlyHbhError_hard he')
      exact absurd ((hasError_walk hk.2).mpr ⟨by omega, by omega, Or.inl he'⟩) (valid e')
    · exact absurd (Or.inr ⟨by omega, hnone, h3⟩) (valid .truncated)
    · have kinds := ((ipv6Walk_props cfg b).2 _ walked).2
      have k : walkKind e' = true := by
        have := List.all_eq_true.mp kinds e' List.mem_cons_self
        simp only [hardOk, Bool.and_eq_true] at this
        exact this.2
      exact absurd ((hasError_walk k).mpr
        ⟨by omega, by omega, Or.inr ⟨by omega, Or.inr ⟨_, walked, List.mem_cons_self⟩⟩⟩) (valid e')
    · exact ⟨p', hd⟩

/-- The receiver accepts exactly the packets that break no must-reject rule
and stay within the receive option limits. -/
theorem decode6_accepts_iff (cfg : Ipv6Config) (b : Bytes) :
    (∃ p, decode6 cfg b = .ok p) ↔ ¬ Ipv6MustReject cfg b ∧ ipv6OptionLimitAt cfg 8 b = none := by
  constructor
  · rintro ⟨p, h⟩
    refine ⟨fun must => ?_, ((decode6_contract cfg).accepts_with_meaning b p h).2⟩
    obtain ⟨e, he⟩ := (decode6_contract cfg).rejects_when_required b (Or.inl must)
    rw [h] at he; cases he
  · rintro ⟨ok, hlim0⟩
    rcases decode6_cases cfg b with ⟨q, hlim, hd⟩ | ⟨_, h1, hd⟩ | ⟨_, h1, h2, hd⟩ |
        ⟨_, h1, h2, e', he', hd⟩ | ⟨_, h1, h2, hnone, h3, hd⟩ |
        ⟨_, h1, h2, hnone, h3, e', es, walked, hd⟩ |
        ⟨_, h1, h2, hnone, h3, tail, p', walked, hp, hd⟩
    · rw [hlim0] at hlim; cases hlim
    · exact absurd ⟨.truncated, Or.inl h1, rfl⟩ ok
    · exact absurd ⟨.badVersion, ⟨by omega, h2⟩, rfl⟩ ok
    · have hard := (Bool.and_eq_true _ _).mp (v6EarlyHbhError_hard he')
      exact absurd ⟨e', (hasError_walk hard.2).mpr ⟨by omega, by omega, Or.inl he'⟩, hard.1⟩ ok
    · exact absurd ⟨.truncated, Or.inr ⟨by omega, hnone, h3⟩, rfl⟩ ok
    · have hard := List.all_eq_true.mp ((ipv6Walk_props cfg b).2 _ walked).2 e' List.mem_cons_self
      simp only [hardOk, Bool.and_eq_true] at hard
      exact absurd ⟨e', (hasError_walk hard.2).mpr
        ⟨by omega, by omega, Or.inr ⟨by omega, Or.inr ⟨_, walked, List.mem_cons_self⟩⟩⟩, hard.1⟩ ok
    · exact ⟨p', hd⟩

theorem example6_walk (cfg : Ipv6Config) :
    ipv6Walk cfg example6 = { exts := [], soft := [], result := .ok (.upper 58 40) } := by
  have pl : v6PayloadLength example6 = 10 := by decide +kernel
  have nh : v6NextHeader example6 = 58 := by decide +kernel
  have ppl : v6PacketPayloadLength example6 = 10 := by decide +kernel
  unfold ipv6Walk
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [pl]; omega)), ppl, nh, pl,
    walkChain.eq_def]
  simp [nhNoNext, nhHopByHop, nhDestination, nhRouting, nhFragment, nhAuth, nhIcmpv6]

theorem example6_early (cfg : Ipv6Config) : v6EarlyHbhError cfg example6 = none := by
  have pl : v6PayloadLength example6 = 10 := by decide +kernel
  unfold v6EarlyHbhError
  simp [pl]

theorem example6_valid (cfg : Ipv6Config) : Ipv6Valid cfg example6 := by
  intro e he
  have ppl : v6PacketPayloadLength example6 = 10 := by decide +kernel
  have len : example6.length = 50 := by decide +kernel
  have ver : v6Version example6 = 6 := by decide +kernel
  cases e with
  | truncated => simp only [Ipv6HasError, ppl, len] at he; omega
  | badVersion => exact he.2 ver
  | _ =>
    obtain ⟨-, -, early | ⟨-, soft | ⟨es, err, -⟩⟩⟩ := (hasError_walk rfl).mp he
    · rw [example6_early] at early; cases early
    · rw [example6_walk] at soft; simp at soft
    · rw [example6_walk] at err; cases err

theorem example6_optionLimit (cfg : Ipv6Config) : ipv6OptionLimitAt cfg 8 example6 = none := by
  have pl : v6PayloadLength example6 = 10 := by decide +kernel
  have nh : v6NextHeader example6 = 58 := by decide +kernel
  have ppl : v6PacketPayloadLength example6 = 10 := by decide +kernel
  have len : example6.length = 50 := by decide +kernel
  have ver : v6Version example6 = 6 := by decide +kernel
  unfold ipv6OptionLimitAt v6EarlyHbhLimit
  simp only [len, ver, pl, nh, ppl, example6_early, nhHopByHop,
    Nat.not_lt_of_le (by omega : 40 ≤ 50), Nat.not_lt_of_le (by omega : 40 + 10 ≤ 50),
    ne_eq, not_true_eq_false, or_self, ↓reduceIte, OfNat.ofNat_ne_zero, false_and]
  rw [walkChainOptionLimit.eq_def]
  simp [nhNoNext, nhHopByHop, nhDestination, nhRouting, nhFragment]

/-- `decode6` accepts the packet with its ICMPv6 Echo Request, under every
recognition profile. -/
theorem decode6_accepts_example (cfg : Ipv6Config) : ∃ p, decode6 cfg example6 = .ok p :=
  (decode6_contract cfg).accepts_valid _ (example6_valid cfg) (example6_optionLimit cfg)

/-- The receiver that rejects everything breaks the contract. -/
theorem ipv6_rejectAll_not_contract (cfg : Ipv6Config) (e : Ipv6ReceiveError) :
    ¬ Ipv6ReceiverContract cfg (fun _ => .error e) := by
  intro c
  obtain ⟨p, h⟩ := c.accepts_valid _ (example6_valid cfg) (example6_optionLimit cfg)
  cases h

/-- Minimal node configuration used for concrete option-limit witnesses. -/
def optionLimitWitnessCfg : Ipv6Config := ⟨fun _ => false, fun _ => true, fun _ => 0⟩

/-- Concrete IPv6 packet with a 16-octet Hop-by-Hop header containing 14 `Pad1`
octets (breaks the 7-octet consecutive padding limit at offset 49). -/
def pad8HbhPacket : Bytes :=
  [0x60, 0, 0, 0, 0, 16, 0, 64] ++ List.replicate 32 (0 : UInt8) ++
  [59, 1] ++ List.replicate 14 (0 : UInt8)

/-- Concrete IPv6 packet with an 8-octet Hop-by-Hop header containing a `PadN`
option with a nonzero data octet at offset 44 (breaks the zero-`PadN` limit at
offset 42). -/
def nonzeroPadNHbhPacket : Bytes :=
  [0x60, 0, 0, 0, 0, 8, 0, 64] ++ List.replicate 32 (0 : UInt8) ++
  [59, 0, 1, 1, 1, 0, 0, 0]

/-- Concrete IPv6 packet with a 24-octet Hop-by-Hop header carrying eight
skip-action (`0x1e`) options followed by a ninth unrecognized action-10 (`0x9e`)
option at offset 58 (no `ipv6Meaning`, yet hits the 8-option limit at 58). -/
def nineOptAction10Packet : Bytes :=
  [0x60, 0, 0, 0, 0, 24, 0, 64] ++ List.replicate 32 (0 : UInt8) ++
  [59, 2,
   0x1e, 0, 0x1e, 0, 0x1e, 0, 0x1e, 0, 0x1e, 0, 0x1e, 0, 0x1e, 0, 0x1e, 0,
   0x9e, 0, 0, 0, 0, 0]

theorem pad8HbhPacket_optionLimit :
    ipv6OptionLimitAt optionLimitWitnessCfg 8 pad8HbhPacket = some 49 := by
  decide +kernel

theorem nonzeroPadNHbhPacket_optionLimit :
    ipv6OptionLimitAt optionLimitWitnessCfg 8 nonzeroPadNHbhPacket = some 42 := by
  decide +kernel

theorem nineOptAction10Packet_optionLimit :
    ipv6OptionLimitAt optionLimitWitnessCfg 8 nineOptAction10Packet = some 58 ∧
    ipv6Meaning optionLimitWitnessCfg nineOptAction10Packet = none := by
  constructor <;> decide +kernel

theorem decode6_rejects_optionLimit_witnesses :
    decode6 optionLimitWitnessCfg pad8HbhPacket = .error (.optionLimit 49) ∧
    decode6 optionLimitWitnessCfg nonzeroPadNHbhPacket = .error (.optionLimit 42) ∧
    decode6 optionLimitWitnessCfg nineOptAction10Packet = .error (.optionLimit 58) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold decode6; rw [pad8HbhPacket_optionLimit]
  · unfold decode6; rw [nonzeroPadNHbhPacket_optionLimit]
  · unfold decode6; rw [nineOptAction10Packet_optionLimit.1]

end Witness
end FictionetSpec.Ip

end
