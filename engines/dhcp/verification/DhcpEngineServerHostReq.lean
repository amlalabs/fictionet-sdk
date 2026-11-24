import DhcpEngineServerPicks

/-! # Host Requirements defaults and the client's subnet

`default_pick` is the spec's `hostReq` (RFC 2131 section 4.3.1, the
Host Requirements default of a recognized parameter, `DhcpHostDefaults`):
`Codes::has` is `codesHas`, option 28's default is the subnet's broadcast
address under the pool's mask, and `host_requirement_bytes` is
`hostRequirement` of the host context. On a sound configuration the pools'
subnet numbers are distinct, so pool row `p` is the spec's subnet of the
client and its mask the spec's `subnetMask`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerDraft DhcpServerReplyCfg DhcpServerPicks DhcpServerReplyMsg

namespace DhcpServerHostReq

/-! ## Pools -/

theorem networks_distinct (c : server.config.Config) (hc : CfgOk c) (i j : Nat)
    (hi : i < c.pools.val.length) (hj : j < c.pools.val.length)
    (h : ip c.pools.val[i].network = ip c.pools.val[j].network) : i = j := by
  have he := ip_inj h
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := (hc.disjoint i j hi hj hlt).1
    rw [he, hc.network j hj] at this
    exact this rfl
  · have := (hc.disjoint j i hj hi hlt).1
    rw [← he, hc.network i hi] at this
    exact this rfl

/-- Pool row `i`'s subnet number is pool `j`'s exactly when `i = j`. -/
theorem networkOf_eq (c : server.config.Config) (hc : CfgOk c) (p : Usize)
    (hp : p.val < c.pools.val.length) (i : Usize) :
    (networkOf c.pools.val i == some (ip (c.pools.val[p.val]'hp).network)) = (i == p) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · intro h
    unfold networkOf at h
    cases hi : c.pools.val[i.val]? with
    | none => rw [hi] at h; simp at h
    | some q =>
      rw [hi] at h
      simp only [Option.map_some, Option.some.injEq] at h
      obtain ⟨hil, hq⟩ := List.getElem?_eq_some_iff.mp hi
      rw [← hq] at h
      exact UScalar.eq_of_val_eq (networks_distinct c hc _ _ hil hp h)
  · rintro rfl
    simp [networkOf, List.getElem?_eq_getElem hp]

/-- The first pool whose subnet number is pool row `p`'s is row `p`: the
pools' subnets are disjoint. -/
theorem find_network (c : server.config.Config) (hc : CfgOk c) (p : Usize)
    (hp : p.val < c.pools.val.length) :
    c.pools.val.find? (fun q => ip q.network == ip (c.pools.val[p.val]'hp).network) =
      some (c.pools.val[p.val]'hp) := by
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨by simp, p.val, hp, rfl, fun k hk => ?_⟩
  have hne : ¬ (ip (c.pools.val[k]'(by omega)).network = ip (c.pools.val[p.val]'hp).network) := by
    intro he
    have := networks_distinct c hc k p.val (by omega) hp he
    omega
  simpa using hne

/-- The mask of pool row `p` is the spec's mask of its subnet. -/
theorem subnetMask_eq (c : server.config.Config) (hc : CfgOk c) (p : Usize)
    (hp : p.val < c.pools.val.length) :
    (specCfg c).subnetMask (ip (c.pools.val[p.val]'hp).network) = ip (c.pools.val[p.val]'hp).mask := by
  have hf := find_network c hc p hp
  show (match c.pools.val.find? (fun q => ip q.network == ip (c.pools.val[p.val]'hp).network) with
    | some q => ip q.mask
    | none => (0xFFFFFFFF : UInt32)) = _
  rw [hf]

/-! ## `Codes::has` -/

theorem codes_has_spec (cs : Codes) (code : U8) :
    Codes.has cs code = ok (codesHas cs (oct code)) := by
  unfold Codes.has codesHas
  obtain ⟨i, hi, hiv⟩ := UScalar.div_spec code (y := 64#u8) (by simp)
  rw [hi, bind_ok]
  simp only [lift, bind_ok]
  have hcv : (UScalar.cast .Usize i).val = code.val / 64 := by
    have h4 := DhcpEngineValues.usize_big32
    have hb : code.val < 256 := by have := code.hBounds; simpa using this
    rw [UScalar.cast_val_eq, hiv]
    have h64 : (64#u8 : U8).val = 64 := rfl
    rw [h64]
    apply Nat.mod_eq_of_lt
    simp only [UScalarTy.numBits]
    omega
  have hlt : (UScalar.cast .Usize i).val < 4 := by
    rw [hcv]; have := code.hBounds; simp at this; omega
  have hcs : cs.val.length = 4 := by simp
  rw [DhcpEncode.array_idx cs _ (by simpa using hlt), bind_ok]
  obtain ⟨r, hr, hrv⟩ := Library.ok_of_spec (UScalar.rem_spec code (y := 64#u8) (by simp))
  rw [hr, bind_ok]
  have hr4 : (UScalar.cast .U32 r).val = code.val % 64 := by
    rw [UScalar.cast_val_eq, hrv]
    simp; omega
  obtain ⟨sh, hsh, hshv⟩ := Library.ok_of_spec
    (UScalar.ShiftRight_spec (cs.val[(UScalar.cast .Usize i).val]'(by omega)) (UScalar.cast .U32 r)
      (by rw [hr4]; simp; omega))
  rw [hsh, bind_ok, Result.ok.injEq]
  have hoct : (oct code).toNat = code.val := rfl
  rw [hoct]
  have hget : cs.val.getD (code.val / 64) 0#u64 = cs.val[(UScalar.cast .Usize i).val]'(by omega) := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    simp [hcv]
  rw [hget]
  have h1v : (1#u64 : U64).val = 1 := rfl
  rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq]
  constructor
  · intro h
    have h1 := congrArg UScalar.val h
    rw [UScalar.val_and, h1v, Nat.and_one_is_mod] at h1
    rw [← hr4, ← hshv.1]
    exact h1
  · intro h
    apply UScalar.eq_of_val_eq
    rw [UScalar.val_and, h1v, Nat.and_one_is_mod, hshv.1, hr4]
    exact h

/-! ## RFC 1122 defaults -/

theorem host_req_bytes_spec (h : HostContext) (hk : 7200 ≤ h.keepalive_interval_seconds.val)
    (code : U8) :
    ∃ len a, host_requirement_bytes h code = ok (len, a) ∧ len.val ≤ 4 ∧
      (if len.val = 0 then none else some (octs (a.val.take len.val))) =
        (DhcpHostDefaults.hostRequirement (ctxOf h) code.val).map (·.bytes) := by
  have hkv : (ctxOf h).keepaliveInterval.val = ip h.keepalive_interval_seconds := by
    have hk' : 7200 ≤ (UInt32.ofNat h.keepalive_interval_seconds.val).toNat := by
      rw [DhcpEngineValues.u32_ofNat_toNat]; exact hk
    simp only [ctxOf, hk', ↓reduceDIte]
    rfl
  by_cases h38 : code.val = 38
  · have : code = 38#u8 := UScalar.eq_of_val_eq (by simpa using h38)
    subst this
    obtain ⟨r24, h24, h24v⟩ := shr_spec h.keepalive_interval_seconds 24#i32 24 rfl (by scalar_tac)
      (by scalar_tac)
    obtain ⟨r16, h16, h16v⟩ := shr_spec h.keepalive_interval_seconds 16#i32 16 rfl (by scalar_tac)
      (by scalar_tac)
    obtain ⟨r8, h8, h8v⟩ := shr_spec h.keepalive_interval_seconds 8#i32 8 rfl (by scalar_tac)
      (by scalar_tac)
    have ha := DhcpEngineValues.u32_lt h.keepalive_interval_seconds
    simp only [host_requirement_bytes, h24, h16, h8, bind_ok, lift]
    refine ⟨_, _, rfl, by simp, ?_⟩
    simp only [show (4#usize : Usize).val = 4 from rfl, Nat.reduceEqDiff, ↓reduceIte,
      DhcpHostDefaults.hostRequirement, show (38#u8 : U8).val = 38 from rfl, Option.map_some,
      DhcpHostDefaults.Value.bytes, hkv]
    congr 1
    change List.map oct [UScalar.cast UScalarTy.U8 r24, UScalar.cast UScalarTy.U8 r16,
      UScalar.cast UScalarTy.U8 r8, UScalar.cast UScalarTy.U8 h.keepalive_interval_seconds] = _
    simp only [DhcpHostDefaults.wordBytes, ip, DhcpEngineValues.u32_ofNat_toNat,
      List.map_cons, List.map_nil, List.cons.injEq, and_true]
    refine ⟨oct_eq_ofNat _ _ ?_, oct_eq_ofNat _ _ ?_, oct_eq_ofNat _ _ ?_, oct_eq_ofNat _ _ ?_⟩ <;>
      simp only [UScalar.cast_val_eq, UScalarTy.numBits, h24v, h16v, h8v] <;> omega
  have hflag : ∀ n, n = 19 ∨ n = 20 ∨ n = 30 ∨ n = 36 ∨ n = 39 → code.val = n →
      ∃ len a, host_requirement_bytes h code = ok (len, a) ∧ len.val ≤ 4 ∧
        (if len.val = 0 then none else some (octs (a.val.take len.val))) =
          (DhcpHostDefaults.hostRequirement (ctxOf h) code.val).map (·.bytes) := by
    intro n hn hcv
    rcases hn with rfl | rfl | rfl | rfl | rfl
    · have hc : code = 19#u8 := UScalar.eq_of_val_eq (by rw [hcv]; rfl)
      subst hc; exact ⟨_, _, rfl, by simp, rfl⟩
    · have hc : code = 20#u8 := UScalar.eq_of_val_eq (by rw [hcv]; rfl)
      subst hc; exact ⟨_, _, rfl, by simp, rfl⟩
    · have hc : code = 30#u8 := UScalar.eq_of_val_eq (by rw [hcv]; rfl)
      subst hc; exact ⟨_, _, rfl, by simp, rfl⟩
    · have hc : code = 36#u8 := UScalar.eq_of_val_eq (by rw [hcv]; rfl)
      subst hc; exact ⟨_, _, rfl, by simp, rfl⟩
    · have hc : code = 39#u8 := UScalar.eq_of_val_eq (by rw [hcv]; rfl)
      subst hc; exact ⟨_, _, rfl, by simp, rfl⟩
  by_cases hf : code.val = 19 ∨ code.val = 20 ∨ code.val = 30 ∨ code.val = 36 ∨ code.val = 39
  · exact hflag code.val hf rfl
  have hnone : DhcpHostDefaults.hostRequirement (ctxOf h) code.val = none := by
    unfold DhcpHostDefaults.hostRequirement
    split <;> simp_all
  refine ⟨0#usize, Array.repeat 4#usize 0#u8, ?_, by simp, by simp [hnone]⟩
  unfold host_requirement_bytes
  split
  all_goals first
    | rfl
    | (exfalso
       first
        | exact hf (by decide)
        | exact h38 (by decide))

theorem ip_or_not (a b : U32) : ip (a ||| ~~~b) = ip a ||| ~~~ ip b := by
  apply UInt32.eq_of_toBitVec_eq
  simp only [ip, DhcpEngineValues.u32_ofNat_toBitVec, UInt32.toBitVec_or, UInt32.toBitVec_not]
  rfl

/-- The shape of a default: none, or at most four octets. -/
def DefaultShape : server.select.Pick → Prop
  | .Nothing => True
  | .Inline len _ => len.val ≤ 4
  | _ => False

/-- `default_pick` is the spec's `hostReq` of the client's subnet. -/
theorem default_pick_spec (c : server.config.Config) (hc : CfgOk c) (p : Usize)
    (hp : p.val < c.pools.val.length) (net : Dhcp.IPv4)
    (hnet : (specCfg c).subnetOf net = ip (c.pools.val[p.val]'hp).network) (code : U8) :
    ∃ pk, server.select.default_pick c p code = ok pk ∧ DefaultShape pk ∧
      ∀ prm, (pickBytes c prm pk).map octs = (specCfg c).hostReq net (oct code) := by
  unfold server.select.default_pick Dhcp.ServerConfig.hostReq
  rw [codes_has_spec, bind_ok]
  have hrec : (specCfg c).recognizesHostParameter (oct code) = codesHas c.recognized (oct code) := rfl
  rw [hrec, hnet, subnetMask_eq c hc p hp]
  cases codesHas c.recognized (oct code)
  · exact ⟨_, rfl, trivial, fun _ => rfl⟩
  simp only [↓reduceIte]
  by_cases h28 : code = 28#u8
  · subst h28
    simp only [↓reduceIte, DhcpEncode.slice_idx _ _ hp, bind_ok, lift]
    obtain ⟨a, ha, hav⟩ := address_octets_spec
      ((c.pools.val[p.val]'hp).network ||| ~~~ (c.pools.val[p.val]'hp).mask)
    rw [ha, bind_ok]
    refine ⟨_, rfl, by simp [DefaultShape], fun prm => ?_⟩
    have hal : a.val.length = 4 := by simp
    simp only [pickBytes, Option.map_some, DhcpHostDefaults.subnetDefault,
      show (oct 28#u8).toNat = 28 from rfl, beq_self_eq_true, ↓reduceIte,
      DhcpHostDefaults.Value.bytes, DhcpHostDefaults.broadcastAddress]
    rw [← ip_or_not, ← hav, show (4#usize : Usize).val = 4 from rfl, List.take_of_length_le (by omega)]
  · have h28' : ¬ (code = 28#u8) := h28
    simp only [h28', ↓reduceIte]
    obtain ⟨len, a, hl, hl4, hlv⟩ := host_req_bytes_spec c.host hc.keepalive code
    rw [hl, bind_ok₂]
    have hne : ((oct code).toNat == 28) = false := by
      have : (oct code).toNat ≠ 28 := fun h => h28 (UScalar.eq_of_val_eq (by
        change code.val = 28 at h; rw [h]; rfl))
      simpa using this
    simp only [DhcpHostDefaults.subnetDefault, hne, Bool.false_eq_true, ↓reduceIte]
    have hoct : (oct code).toNat = code.val := rfl
    have hctx : (specCfg c).hostContext = ctxOf c.host := rfl
    rw [hoct, hctx, ← hlv]
    by_cases h0 : len = 0#usize
    · simp only [h0, ↓reduceIte]
      exact ⟨_, rfl, trivial, fun _ => rfl⟩
    · have h0' : len.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq (by rw [h]; rfl))
      simp only [h0, ↓reduceIte, h0']
      exact ⟨_, rfl, hl4, fun _ => rfl⟩

end DhcpServerHostReq
