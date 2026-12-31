import DhcpEngine.Lemmas.Server.Picks
import DhcpEngine.Effect.Server.Select.DefaultPick
import DhcpEngine.Effect.Client.CodesHas
import DhcpEngine.Effect.Client.HostRequirementBytes

/-! # Host Requirements defaults and the client's subnet

`default_pick` is the spec's `hostReq` (RFC 2131 section 4.3.1, the
Host Requirements default of a recognized parameter, `DhcpHostDefaults`):
`Codes::has` is `codesHas`, option 28's default is the subnet's broadcast
address under the pool's mask, and `host_requirement_bytes` is
`hostRequirement` of the host context. On a sound configuration the pools'
subnet numbers are distinct, so pool row `p` is the spec's subnet of the
client and its mask the spec's `subnetMask`, which `perSubnet` gives when no
row does. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerDraft DhcpServerReplyCfg DhcpServerPicks DhcpServerReplyMsg

namespace DhcpServerHostReq

/-! ## Pools -/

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
      exact UScalar.eq_of_val_eq (hc.network_inj hil hp (ip_inj h))
  · rintro rfl
    simp [networkOf, List.getElem?_eq_getElem hp]

/-- Pool row `p` is the first pool of its subnet number. -/
theorem pool_find (c : server.config.Config) (hc : CfgOk c) (p : Usize)
    (hp : p.val < c.pools.val.length) :
    c.pools.val.find? (fun q => ip q.network == ip (c.pools.val[p.val]'hp).network) =
      some (c.pools.val[p.val]'hp) := by
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨by simp, p.val, hp, ⟨rfl, fun k hk => ?_⟩⟩
  have hne : ¬ (ip (c.pools.val[k]'(by omega)).network = ip (c.pools.val[p.val]'hp).network) := by
    intro he
    have := hc.network_inj (by omega) hp (ip_inj he)
    omega
  simpa using hne

/-- The mask of pool row `p` is the spec's mask of its subnet. -/
theorem subnetMask_eq (c : server.config.Config) (hc : CfgOk c) (p : Usize)
    (hp : p.val < c.pools.val.length) :
    (specCfg c).subnetMask (ip (c.pools.val[p.val]'hp).network) = ip (c.pools.val[p.val]'hp).mask :=
        by
  show (match c.pools.val.find? (fun q => ip q.network == ip (c.pools.val[p.val]'hp).network) with
    | some q => ip q.mask
    | none => (0xFFFFFFFF : UInt32)) = _
  rw [pool_find c hc p hp]

/-- Where `perSubnet`'s value comes from: a row of the subnet, or for the
subnet mask the mask of its pool. -/
theorem perSubnet_some {c : server.config.Config} {s : Dhcp.IPv4} {t : UInt8} {x : Dhcp.Bytes}
    (h : (specCfg c).perSubnet s t = some x) :
    (∃ r ∈ c.subnets.val, networkOf c.pools.val r.pool = some s ∧ oct r.code = t ∧
      x = spanOf c.values.val r.value) ∨
    (t = 1 ∧ ∃ q ∈ c.pools.val, ip q.network = s ∧ x = DhcpHostDefaults.wordBytes (ip q.mask)) := by
  simp only [specCfg, Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_some_iff,
    Option.map_eq_some_iff] at h
  rcases h with ⟨r, hr, rfl⟩ | ⟨-, h⟩
  · have hp := List.find?_some hr
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    exact Or.inl ⟨r, List.mem_of_find?_eq_some hr, hp.1, hp.2, rfl⟩
  · split at h
    · rename_i h1
      obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
      exact Or.inr ⟨by simpa using h1, q, List.mem_of_find?_eq_some hq,
        by simpa using List.find?_some hq, rfl⟩
    · cases h

/-- A pool's mask meets RFC 2132 section 3.3: it is not zero, since the pool leases an address
usable under it. -/
theorem mask_decode {p : server.config.PoolRow} (hp : PoolOk p) :
    (Dhcp.Kind.subnetMask.decode (DhcpHostDefaults.wordBytes (ip p.mask))).isSome = true := by
  have hne : ip p.mask ≠ 0 := fun h => by
    have hu := hp.firstUsable
    simp [h, Dhcp.usableAddress, Dhcp.reservedNetwork] at hu
  have hbits : ~~~ ip p.mask &&& (~~~ ip p.mask + 1) = 0 := by
    obtain ⟨k, hk, hm⟩ := hp.mask
    simp only [ip, hm]
    exact (by decide : ∀ k ≤ 32, ~~~ UInt32.ofNat (2 ^ 32 - 2 ^ k) &&&
      (~~~ UInt32.ofNat (2 ^ 32 - 2 ^ k) + 1) = 0) k hk
  simp [Dhcp.Kind.decode, Dhcp.Kind.lengthOk, word32_wordBytes, hbits, hne,
    show (DhcpHostDefaults.wordBytes (ip p.mask)).length = 4 from rfl]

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
    rw [DhcpEffect.host_requirement_bytes_keepalive h _ rfl]
    simp only [h24, h16, h8, bind_ok, lift]
    refine ⟨_, _, rfl, ⟨by simp, ?_⟩⟩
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
    have hfl : DhcpEffect.hostFlag code := by
      unfold DhcpEffect.hostFlag; rw [hcv]; rcases hn with rfl | rfl | rfl | rfl | rfl <;> simp
    rw [DhcpEffect.host_requirement_bytes_flag h code hfl]
    rcases hn with rfl | rfl | rfl | rfl | rfl
    · have hc : code = 19#u8 := UScalar.eq_of_val_eq (by rw [hcv]; rfl)
      subst hc; exact ⟨_, _, rfl, ⟨by simp, rfl⟩⟩
    · have hc : code = 20#u8 := UScalar.eq_of_val_eq (by rw [hcv]; rfl)
      subst hc; exact ⟨_, _, rfl, ⟨by simp, rfl⟩⟩
    · have hc : code = 30#u8 := UScalar.eq_of_val_eq (by rw [hcv]; rfl)
      subst hc; exact ⟨_, _, rfl, ⟨by simp, rfl⟩⟩
    · have hc : code = 36#u8 := UScalar.eq_of_val_eq (by rw [hcv]; rfl)
      subst hc; exact ⟨_, _, rfl, ⟨by simp, rfl⟩⟩
    · have hc : code = 39#u8 := UScalar.eq_of_val_eq (by rw [hcv]; rfl)
      subst hc; exact ⟨_, _, rfl, ⟨by simp, rfl⟩⟩
  by_cases hf : code.val = 19 ∨ code.val = 20 ∨ code.val = 30 ∨ code.val = 36 ∨ code.val = 39
  · exact hflag code.val hf rfl
  have hnone : DhcpHostDefaults.hostRequirement (ctxOf h) code.val = none := by
    unfold DhcpHostDefaults.hostRequirement
    split <;> simp_all
  exact ⟨0#usize, Array.repeat 4#usize 0#u8,
    DhcpEffect.host_requirement_bytes_none h code hf h38, ⟨by simp, by simp [hnone]⟩⟩

theorem ip_or (a b : U32) : ip (a ||| b) = ip a ||| ip b := by
  apply UInt32.eq_of_toBitVec_eq
  simp only [ip, DhcpEngineValues.u32_ofNat_toBitVec, UInt32.toBitVec_or]
  rfl

theorem ip_not (a : U32) : ip (~~~a) = ~~~ip a := by
  apply UInt32.eq_of_toBitVec_eq
  simp only [ip, DhcpEngineValues.u32_ofNat_toBitVec, UInt32.toBitVec_not]
  rfl

/-- The address the code derives is the rules' broadcast address. -/
theorem ip_broadcast (a m : U32) : ip (DhcpEffect.broadcastAddress a m) =
    DhcpHostDefaults.broadcastAddress (ip a) (ip m) := by
  have h : ip m ||| 1 = 0xffffffff ↔ m ||| 1#u32 = 4294967295#u32 := by
    rw [show (1 : UInt32) = ip 1#u32 from rfl, ← ip_or]
    exact ⟨fun e => ip_inj e, congrArg ip⟩
  simp only [DhcpEffect.broadcastAddress, DhcpHostDefaults.broadcastAddress, h, apply_ite ip,
    ip_or, ip_not]
  rfl

/-- The shape of a default: none, or at most four octets. -/
def DefaultShape : server.select.Pick → Prop
  | .Nothing => True
  | .Default len _ => len.val ≤ 4
  | _ => False

/-- `default_pick` is the spec's `hostReq` of the client's subnet. -/
theorem default_pick_spec (c : server.config.Config) (hc : CfgOk c) (p : Usize)
    (hp : p.val < c.pools.val.length) (net : Dhcp.IPv4)
    (hnet : (specCfg c).subnetOf net = ip (c.pools.val[p.val]'hp).network) (code : U8) :
    ∃ pk, server.select.default_pick c p code = ok pk ∧ DefaultShape pk ∧
      ∀ prm, (pickBytes c prm pk).map octs = (specCfg c).hostReq net (oct code) := by
  unfold Dhcp.ServerConfig.hostReq
  have hrec : (specCfg c).recognizesHostParameter (oct code) = codesHas c.rules.recognized
      (oct code) := rfl
  rw [hrec, hnet, subnetMask_eq c hc p hp]
  cases hcr : codesHas c.rules.recognized (oct code)
  · exact ⟨_, DhcpServerSelect.default_pick_unrecognized c p code (by rw [codes_has_spec, hcr]),
      trivial, fun _ => rfl⟩
  simp only [↓reduceIte]
  by_cases h28 : code = 28#u8
  · subst h28
    obtain ⟨a, ha, hav⟩ := address_octets_spec
      (DhcpEffect.broadcastAddress (c.pools.val[p.val]'hp).network (c.pools.val[p.val]'hp).mask)
    refine ⟨_, DhcpServerSelect.default_pick_broadcast c p a (by rw [codes_has_spec, hcr]) hp ha,
      by simp [DefaultShape], fun prm => ?_⟩
    have hal : a.val.length = 4 := by simp
    simp only [pickBytes, Option.map_some, DhcpHostDefaults.subnetDefault,
      show (oct 28#u8).toNat = 28 from rfl, beq_self_eq_true, ↓reduceIte,
      DhcpHostDefaults.Value.bytes]
    rw [← ip_broadcast, ← hav, show (4#usize : Usize).val = 4 from rfl, List.take_of_length_le
        (by omega)]
  · obtain ⟨len, a, hl, ⟨hl4, hlv⟩⟩ := host_req_bytes_spec c.rules.host hc.rules.keepalive code
    rw [DhcpServerSelect.default_pick_host c p code len a (by rw [codes_has_spec, hcr]) h28 hl]
    have hne : ((oct code).toNat == 28) = false := by
      have : (oct code).toNat ≠ 28 := fun h => h28 (UScalar.eq_of_val_eq (by
        change code.val = 28 at h; rw [h]; rfl))
      simpa using this
    simp only [DhcpHostDefaults.subnetDefault, hne, Bool.false_eq_true, ↓reduceIte]
    have hoct : (oct code).toNat = code.val := rfl
    have hctx : (specCfg c).hostContext = ctxOf c.rules.host := rfl
    rw [hoct, hctx, ← hlv]
    by_cases h0 : len = 0#usize
    · simp only [h0, ↓reduceIte]
      exact ⟨_, rfl, trivial, fun _ => rfl⟩
    · have h0' : len.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq (by rw [h]; rfl))
      simp only [h0, ↓reduceIte, h0']
      exact ⟨_, rfl, hl4, fun _ => rfl⟩

end DhcpServerHostReq
