import DhcpClientIdentified

/-! # A lease's server and timers

`facts_spec`: the translated `facts` reads the four options a lease is
built from: the server identifier (option 54), the lease time (51), and
the explicit renewal (58) and rebinding (59) times. `times_spec`: from
them, `times` is `leaseFrom` (RFC 2131 sections 3.3, 4.4.1 and 4.4.5) in
every part but the configuration, which `acceptAck` replaces: the same
`none` for an incoherent lease, and the same server and absolute timers
from the request's first send. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open TableProofs (ok_of_spec)

namespace DhcpClient

/-! ## Moments -/

theorem lt_t_spec (a b : Option U64) :
    lt_t a b = ok (Dhcp.ltT (a.map (·.val)) (b.map (·.val))) := by
  cases a with
  | none => rfl
  | some x =>
    cases b with
    | none => rfl
    | some y =>
      simp only [lt_t, Option.map_some, Dhcp.ltT]
      rw [decide_eq_decide.mpr (UScalar.lt_equiv x y)]

/-- The milliseconds of a 32-bit second count fit 64 bits, eight times over. -/
theorem ms_bound (n : U32) : 1000 * n.val * 8 < 2 ^ 63 := by
  have := n.hBounds
  scalar_tac

theorem cast_u64 (n : U32) : (UScalar.cast .U64 n).val = n.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by scalar_tac)

/-- `relative_timer` for the two pairs of default fractions (1/2 and 7/8). -/
theorem relative_timer_spec (lease : Duration) (explicit : Option Duration) (num den : U64)
    (hn : num.val ≤ 8) (hd : 0 < den.val) :
    ∃ o, relative_timer lease explicit num den = ok o ∧
      o.map (·.val) = DhcpEngineSpec.relativeTimer (dur lease) (explicit.map dur) num.val den.val ∧
      o.all (fun t => t.val < 2 ^ 63) := by
  cases explicit with
  | some d =>
    cases d with
    | Infinity => exact ⟨none, rfl, rfl, rfl⟩
    | Seconds n =>
      have hb := ms_bound n
      obtain ⟨i1, h1, h1v⟩ := ok_of_spec (U64.mul_spec (x := 1000#u64) (y := UScalar.cast .U64 n)
        (by rw [cast_u64]; scalar_tac))
      refine ⟨some i1, ?_, ?_, ?_⟩
      · simp [relative_timer, lift, h1]
      · simp [DhcpEngineSpec.relativeTimer, dur, h1v]
      · simp only [Option.all_some, decide_eq_true_eq]
        rw [h1v, cast_u64]; simp; omega
  | none =>
    cases lease with
    | Infinity => exact ⟨none, rfl, rfl, rfl⟩
    | Seconds n =>
      have hb := ms_bound n
      obtain ⟨i1, h1, h1v⟩ := ok_of_spec (U64.mul_spec (x := 1000#u64) (y := UScalar.cast .U64 n)
        (by rw [cast_u64]; scalar_tac))
      have h1v' : i1.val = 1000 * n.val := by rw [h1v, cast_u64]; simp
      obtain ⟨i2, h2, h2v⟩ := ok_of_spec (U64.mul_spec (x := i1) (y := num)
        (by rw [h1v']; have : 1000 * n.val * num.val ≤ 1000 * n.val * 8 :=
              Nat.mul_le_mul_left _ hn
            scalar_tac))
      obtain ⟨i3, h3, h3v⟩ := ok_of_spec (U64.div_spec i2 (y := den) (by scalar_tac))
      refine ⟨some i3, ?_, ?_, ?_⟩
      · simp [relative_timer, lift, h1, h2, h3]
      · simp [DhcpEngineSpec.relativeTimer, dur, h3v, h2v, h1v']
      · simp only [Option.all_some, decide_eq_true_eq]
        rw [h3v, h2v, h1v']
        have : 1000 * n.val * num.val ≤ 1000 * n.val * 8 := Nat.mul_le_mul_left _ hn
        have := Nat.div_le_self (1000 * n.val * num.val) den.val
        omega

/-- `deadline` from an origin within `LIMIT`. -/
theorem deadline_spec (origin : U64) (d : Duration) (ho : origin.val ≤ limit) :
    ∃ o, deadline origin d = ok o ∧ o.map (·.val) = DhcpEngineSpec.deadline origin.val (dur d) ∧
      o.all (fun t => t.val < 2 ^ 63) := by
  simp only [limit] at ho
  cases d with
  | Infinity => exact ⟨none, rfl, rfl, rfl⟩
  | Seconds n =>
    have hb := ms_bound n
    obtain ⟨i1, h1, h1v⟩ := ok_of_spec (U64.mul_spec (x := 1000#u64) (y := UScalar.cast .U64 n)
      (by rw [cast_u64]; scalar_tac))
    have h1v' : i1.val = 1000 * n.val := by rw [h1v, cast_u64]; simp
    obtain ⟨i2, h2, h2v⟩ := ok_of_spec (U64.add_spec (x := origin) (y := i1)
      (by rw [h1v']; scalar_tac))
    refine ⟨some i2, ?_, ?_, ?_⟩
    · simp [deadline, lift, h1, h2]
    · simp [DhcpEngineSpec.deadline, dur, h2v, h1v']
    · simp only [Option.all_some, decide_eq_true_eq]
      rw [h2v, h1v']; omega

/-- `after` from an origin within `LIMIT`, by an offset under 2^63. -/
theorem after_spec (origin : U64) (o : Option U64) (ho : origin.val ≤ limit)
    (hb : o.all (fun t => t.val < 2 ^ 63)) :
    ∃ r, after origin o = ok r ∧ r.map (·.val) = (o.map (·.val)).map (origin.val + ·) := by
  simp only [limit] at ho
  cases o with
  | none => exact ⟨none, rfl, rfl⟩
  | some t =>
    simp only [Option.all_some, decide_eq_true_eq] at hb
    obtain ⟨i, h, hv⟩ := ok_of_spec (U64.add_spec (x := origin) (y := t) (by scalar_tac))
    exact ⟨some i, by simp [after, h], by simp [hv]⟩

/-! ## Addresses a host may use (RFC 1122 section 3.2.1.3) -/

theorem w32_not (m : U32) : w32 (~~~m) = ~~~(w32 m) := by
  apply UInt32.toNat_inj.mp
  rw [w32_toNat, UInt32.toNat_not, w32_toNat]
  show (~~~m).bv.toNat = _
  rw [show (~~~m).bv = ~~~m.bv from rfl, BitVec.toNat_not]
  rfl

theorem w32_land (x y : U32) : w32 (x &&& y) = w32 x &&& w32 y := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_and, w32_toNat, w32_toNat, w32_toNat, UScalar.val_and]

theorem w32_pred (h i : U32) (hpos : 1 ≤ h.val) (hi : i.val = h.val - 1) :
    w32 i = w32 h - 1 := by
  apply UInt32.toNat_inj.mp
  have hle : (1 : UInt32) ≤ w32 h := by
    rw [UInt32.le_iff_toNat_le, w32_toNat]
    exact hpos
  rw [UInt32.toNat_sub_of_le _ _ hle, w32_toNat, w32_toNat, hi]
  rfl

theorem w32_shr (x z : U32) (b : UInt32) (n : Nat) (hz : z.val = x.val >>> n)
    (hb : b.toNat = n) (hn : n < 32) : w32 z = w32 x >>> b := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_shiftRight, w32_toNat, w32_toNat, hb, Nat.mod_eq_of_lt hn, hz]

theorem bne_w32 (x y : U32) : (x != y) = (w32 x != w32 y) := by
  rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne, ne_eq, ne_eq]
  exact not_congr (w32_eq_iff x y).symm

theorem eq_w32 (x y : U32) : decide (x = y) = (w32 x == w32 y) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq]
  exact (w32_eq_iff x y).symm

theorem lt_w32 (x y : U32) : decide (x < y) = decide (w32 x < w32 y) := by
  apply decide_eq_decide.mpr
  rw [UScalar.lt_equiv, UInt32.lt_iff_toNat_lt, w32_toNat, w32_toNat]

/-- `host_address` is `hostAddress` (RFC 1122 section 3.2.1.3). -/
theorem host_address_spec (a : U32) :
    host_address a = ok (DhcpEngineSpec.hostAddress (w32 a)) := by
  obtain ⟨f, hf, hfv, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec a 24#i32
    (by decide) (by decide))
  obtain ⟨i, hi, hiv, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec a 28#i32
    (by decide) (by decide))
  unfold host_address DhcpEngineSpec.hostAddress
  rw [hf, bind_ok, hi, bind_ok, ← w32_shr a f 24 24 hfv rfl (by decide),
    ← w32_shr a i 28 28 hiv rfl (by decide), show (0 : UInt32) = w32 0#u32 from rfl,
    show (127 : UInt32) = w32 127#u32 from rfl, show (14 : UInt32) = w32 14#u32 from rfl,
    ← bne_w32, ← bne_w32, ← lt_w32]

/-- `reserved_host` is `reservedHost`: a host part of at least two bits
that is all zeros or all ones (RFC 1122 section 3.2.1.3, RFC 3021 section
2.1). -/
theorem reserved_host_spec (a mask : U32) :
    reserved_host a mask = ok (DhcpEngineSpec.reservedHost (w32 a) (w32 mask)) := by
  unfold reserved_host DhcpEngineSpec.reservedHost
  simp only [lift, bind_ok, ← w32_not]
  by_cases hz : ~~~mask = 0#u32
  · rw [ite_eq_left hz, hz, show w32 0#u32 = 0 from rfl]
    simp
  · rw [ite_eq_right hz]
    have hpos : 1 ≤ (~~~mask).val := by
      have hne : (~~~mask).val ≠ 0 := fun e => hz (UScalar.eq_of_val_eq (by rw [e]; rfl))
      omega
    obtain ⟨i, hi, hiv⟩ := ok_of_spec (U32.sub_spec (x := ~~~mask) (y := 1#u32)
      (by simpa using hpos))
    rw [hi, bind_ok]
    have hw0 : (w32 (~~~mask) != 0) = true := by
      rw [show (0 : UInt32) = w32 0#u32 from rfl, ← bne_w32]
      simpa using hz
    rw [hw0, Bool.true_and, ← w32_pred (~~~mask) i hpos hiv.1, ← w32_land, ← w32_land,
      show (0 : UInt32) = w32 0#u32 from rfl, ← bne_w32, ← eq_w32, ← eq_w32]

/-- `usable` is `usableAddress` with the message's own subnet mask. -/
theorem usable_spec (a : U32) (mask : Option U32) :
    usable a mask = ok (DhcpEngineSpec.hostAddress (w32 a) &&
      !((mask.map w32).any (DhcpEngineSpec.reservedHost (w32 a)))) := by
  unfold usable
  rw [host_address_spec, bind_ok]
  cases DhcpEngineSpec.hostAddress (w32 a) with
  | false => simp
  | true =>
    cases mask with
    | none => rfl
    | some m => simp [reserved_host_spec]

/-! ## The subnet mask -/

/-- An address option's value is its address. -/
theorem value_addr (w : Dhcp.Message) (c : UInt8) (hk : Dhcp.kindOf c = some .addr) :
    w.value c = (w.addrOpt c).map Dhcp.Value.addr := by
  unfold Dhcp.Message.addrOpt Dhcp.Message.value
  cases ho : w.opts c with
  | none => simp
  | some v =>
    simp only [hk, Dhcp.Kind.decode, Dhcp.Kind.lengthOk]
    by_cases h4 : v.length = 4 <;> simp [h4]

/-- The subnet mask parameter of a message: the one row with code 1. -/
theorem parametersOfWire_find_mask (w : Dhcp.Message) :
    (DhcpEngineSpec.Interface.parametersOfWire w).find? (fun p => p.code == 1) =
      (w.addrOpt 1).map (fun x => ⟨1, .addr x⟩) := by
  unfold DhcpEngineSpec.Interface.parametersOfWire
  rw [List.range_eq_range', List.range'_succ, List.range'_succ]
  have h0 : DhcpEngineSpec.configurationCode (UInt8.ofNat 0) = false := by decide
  have h1 : DhcpEngineSpec.configurationCode (UInt8.ofNat 1) = true := by decide
  have hrest : ∀ x ∈ (List.range' 2 254).filterMap (fun n =>
      let c := UInt8.ofNat n
      if DhcpEngineSpec.configurationCode c = true then
        ((w.value c).bind DhcpEngineSpec.Interface.valueOfWire).map (DhcpEngineSpec.Parameter.mk c)
      else none), ¬ (x.code == 1) = true := by
    intro x hx
    obtain ⟨n, hn, hf⟩ := List.mem_filterMap.mp hx
    rw [List.mem_range'_1] at hn
    simp only at hf
    split at hf
    · obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.mp hf
      simp only [beq_iff_eq]
      intro e
      have := congrArg UInt8.toNat e
      simp [UInt8.toNat_ofNat] at this
      omega
    · cases hf
  simp only [List.filterMap_cons, Nat.reduceAdd, h0, Bool.false_eq_true, ↓reduceIte, h1]
  have hv1 : w.value (UInt8.ofNat 1) = (w.addrOpt 1).map Dhcp.Value.addr := value_addr w 1 (by decide)
  rw [hv1]
  cases hm : w.addrOpt 1 with
  | none =>
    simp only [Option.map_none, Option.bind_none]
    exact List.find?_eq_none.mpr hrest
  | some x =>
    simp [DhcpEngineSpec.Interface.valueOfWire]

/-- The subnet mask among a message's parameters (`subnetMask`) is its
option 1 when that is an address. -/
theorem subnetMask_parametersOfWire (w : Dhcp.Message) :
    DhcpEngineSpec.subnetMask (DhcpEngineSpec.Interface.parametersOfWire w) = w.addrOpt 1 := by
  unfold DhcpEngineSpec.subnetMask
  rw [parametersOfWire_find_mask]
  cases w.addrOpt 1 <;> rfl

/-- The address test of `leaseFrom` (`usableAddress`) as `usable` computes
it, from the message's own subnet mask. -/
theorem usableAddress_mask (a : UInt32) (ps : List DhcpEngineSpec.Parameter)
    (mask : Option U32) (hm : mask.map w32 = DhcpEngineSpec.subnetMask ps) :
    DhcpEngineSpec.usableAddress a ps =
      (DhcpEngineSpec.hostAddress a && !((mask.map w32).any (DhcpEngineSpec.reservedHost a))) := by
  unfold DhcpEngineSpec.usableAddress
  rw [hm]

/-! ## The four options -/

section Client

variable {B : Type} {OFFERS OUT : Usize} {inst : core.convert.AsRef B (Slice U8)}
  {cl : core.clone.Clone B} {bytes : B → Slice U8}

/-- The options a lease is built from, as the client holds them. -/
structure FactsOf (f : Facts) (m : DhcpEngineSpec.Message) : Prop where
  server : f.server_id.map w32 = m.serverId
  lease : f.lease_time.map dur = m.leaseTime
  renewal : f.renewal.map dur = m.renewalTime
  rebinding : f.rebinding.map dur = m.rebindingTime
  mask : f.mask.map w32 = DhcpEngineSpec.subnetMask m.parameters

theorem msgOf_durations {m : Received B} (hd : Decoded bytes m) :
    (msgOf bytes m).leaseTime = (wireOf bytes m).durationOpt 51 ∧
    (msgOf bytes m).renewalTime = (wireOf bytes m).durationOpt 58 ∧
    (msgOf bytes m).rebindingTime = (wireOf bytes m).durationOpt 59 := by
  rw [msgOf_eq hd]
  exact ⟨rfl, rfl, rfl⟩

/-- `duration_option` on a duration code is the message's duration. -/
theorem duration_option_msg (hb : AsBytes inst bytes) (s : Client B OFFERS OUT)
    (m : Received B) (code : U8) (hr : Reads s bytes m)
    (hk : Dhcp.kindOf (w8 code) = some .duration) :
    ∃ d sc, Client.duration_option inst cl s m code = ok (d, { s with scratch := sc }) ∧
      sc.val.length = s.scratch.val.length ∧
      d.map dur = (wireOf bytes m).durationOpt (w8 code) := by
  obtain ⟨d, sc, h, hl, hv⟩ := duration_option_spec (cl := cl) hb s m code hr
  refine ⟨d, sc, h, hl, ?_⟩
  rw [hv, durationOpt_wordOf _ _ hk, wireOf_opts]
  rfl

/-- `received_mask`: the message's subnet mask (`subnetMask` of its
parameters). Only the scratch buffer changes. -/
theorem received_mask_spec (hb : AsBytes inst bytes) (s : Client B OFFERS OUT)
    (hsc : s.scratch.val.length = 65507) (m : Received B) (hd : Decoded bytes m)
    (hr : Reads s bytes m) :
    ∃ o sc, Client.received_mask inst cl s m = ok (o, { s with scratch := sc }) ∧
      sc.val.length = s.scratch.val.length ∧
      o.map w32 = DhcpEngineSpec.subnetMask (msgOf bytes m).parameters := by
  rw [msgOf_parameters hd, subnetMask_parametersOfWire]
  obtain ⟨sc1, hp, hl1⟩ := client_parameter_spec (cl := cl) hb s hsc m 1#u8 hr
  have hany : (DhcpEngineSpec.Interface.parametersOfWire (wireOf bytes m)).any
      (fun p => p.code == w8 1#u8) = ((wireOf bytes m).addrOpt 1).isSome := by
    have := congrArg Option.isSome (parametersOfWire_find_mask (wireOf bytes m))
    rw [Option.isSome_map] at this
    rw [← this, show w8 1#u8 = 1 from rfl, Bool.eq_iff_iff, List.find?_isSome, List.any_eq_true]
  unfold Client.received_mask
  rw [hp, hany, bind_ok]
  cases ha : (wireOf bytes m).addrOpt 1 with
  | none => exact ⟨none, sc1, by simp, hl1, rfl⟩
  | some x =>
    obtain ⟨w, sc2, hw, hl2, hwv⟩ := word_spec (cl := cl) hb { s with scratch := sc1 } m 1#u8
      (hr.scratch sc1 hl1)
    refine ⟨w, sc2, by simpa using hw, by rw [hl2, hl1], ?_⟩
    rw [hwv, ← wireOf_opts, ← addrOpt_wordOf _ _ (by decide), show DhcpRead.ofW 1#u8 = 1 from rfl,
      ha]

/-- `facts`: the server identifier, the three lease times and the subnet
mask of the message. Only the scratch buffer changes. -/
theorem facts_spec (hb : AsBytes inst bytes) (s : Client B OFFERS OUT) (m : Received B)
    (hsc : s.scratch.val.length = 65507) (hd : Decoded bytes m) (hr : Reads s bytes m) :
    ∃ f sc, Client.facts inst cl s m = ok (f, { s with scratch := sc }) ∧
      sc.val.length = s.scratch.val.length ∧ FactsOf f (msgOf bytes m) := by
  obtain ⟨hl51, hl58, hl59⟩ := msgOf_durations hd
  obtain ⟨w, sc1, h1, hl1, hv1⟩ := word_spec (cl := cl) hb s m 54#u8 hr
  have hr1 := hr.scratch sc1 hl1
  obtain ⟨d1, sc2, h2, hl2, hv2⟩ := duration_option_msg (cl := cl) hb _ m 51#u8 hr1 (by decide)
  have hr2 := hr1.scratch sc2 hl2
  obtain ⟨d2, sc3, h3, hl3, hv3⟩ := duration_option_msg (cl := cl) hb _ m 58#u8 hr2 (by decide)
  have hr3 := hr2.scratch sc3 hl3
  obtain ⟨d3, sc4, h4, hl4, hv4⟩ := duration_option_msg (cl := cl) hb _ m 59#u8 hr3 (by decide)
  have hr4 := hr3.scratch sc4 hl4
  obtain ⟨mk, sc5, h5, hl5, hv5⟩ := received_mask_spec (cl := cl) hb _
    (by simp only at hl1 hl2 hl3 hl4 ⊢; omega) m hd hr4
  refine ⟨⟨w, d1, d2, d3, mk⟩, sc5, ?_, by simp only at hl1 hl2 hl3 hl4 hl5; omega,
    ?_, ?_, ?_, ?_, ?_⟩
  · unfold Client.facts
    simp [h1, h2, h3, h4, h5]
  · rw [msgOf_serverId hd, addrOpt_wordOf _ _ (by decide), wireOf_opts]
    exact hv1
  · rw [hl51]; exact hv2
  · rw [hl58]; exact hv3
  · rw [hl59]; exact hv4
  · exact hv5

/-! ## The timers -/

/-- The parts of a lease `times` computes. -/
def timesOf (t : Times) : UInt32 × Option Nat × Option Nat × Option Nat :=
  (w32 t.server, t.t1.map (·.val), t.t2.map (·.val), t.expires.map (·.val))

/-- The same parts of a spec lease. -/
def leaseTimes (l : DhcpEngineSpec.Lease) : UInt32 × Option Nat × Option Nat × Option Nat :=
  (l.server, l.t1, l.t2, l.expires)

/-- `leaseFrom` keeps the origin it is given. -/
theorem leaseFrom_origin {origin : Nat} {m : DhcpEngineSpec.Message} {l : DhcpEngineSpec.Lease}
    (h : DhcpEngineSpec.leaseFrom origin m = some l) : l.origin = origin := by
  unfold DhcpEngineSpec.leaseFrom at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨d, -, sv, -, h⟩ := h
  split at h
  · cases h
  · cases h; rfl

/-- `times` is `leaseFrom` from the request's first send, but for the
configuration. -/
theorem times_spec (s : Client B OFFERS OUT) (yiaddr : U32) (f : Facts)
    (m : DhcpEngineSpec.Message) (hf : FactsOf f m) (hy : m.yiaddr = w32 yiaddr)
    (ho : s.request_at.val ≤ limit) :
    ∃ t, Client.times inst cl s yiaddr f = ok t ∧
      t.map timesOf = (DhcpEngineSpec.leaseFrom s.request_at.val m).map leaseTimes := by
  unfold DhcpEngineSpec.leaseFrom
  rw [← hf.lease, ← hf.server, ← hf.renewal, ← hf.rebinding, hy]
  unfold Client.times
  cases hlt : f.lease_time with
  | none => exact ⟨none, rfl, rfl⟩
  | some d =>
    cases hsv : f.server_id with
    | none => exact ⟨none, rfl, by simp⟩
    | some sv =>
      simp only [Option.map_some, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
      rw [usableAddress_mask _ _ f.mask hf.mask]
      have hus := usable_spec yiaddr f.mask
      cases hU : (DhcpEngineSpec.hostAddress (w32 yiaddr) &&
          !((f.mask.map w32).any (DhcpEngineSpec.reservedHost (w32 yiaddr))))
      · rw [hU] at hus
        exact ⟨none, by simp [hus], by simp⟩
      rw [hU] at hus
      obtain ⟨r1, h1, h1v, h1b⟩ := relative_timer_spec d f.renewal 1#u64 2#u64 (by simp) (by simp)
      obtain ⟨r2, h2, h2v, h2b⟩ := relative_timer_spec d f.rebinding 7#u64 8#u64 (by simp) (by simp)
      obtain ⟨re, he, hev, heb⟩ := deadline_spec 0#u64 d (by simp)
      obtain ⟨a1, ha1, ha1v⟩ := after_spec s.request_at r1 ho h1b
      obtain ⟨a2, ha2, ha2v⟩ := after_spec s.request_at r2 ho h2b
      obtain ⟨ae, hae, haev⟩ := after_spec s.request_at re ho heb
      have h1v' : r1.map (·.val) = DhcpEngineSpec.relativeTimer (dur d) (f.renewal.map dur) 1 2 := by
        rw [h1v]; rfl
      have h2v' : r2.map (·.val) = DhcpEngineSpec.relativeTimer (dur d) (f.rebinding.map dur) 7 8 := by
        rw [h2v]; rfl
      have hev' : re.map (·.val) = DhcpEngineSpec.deadline 0 (dur d) := by
        rw [hev]; rfl
      rw [← h1v', ← h2v', ← hev']
      clear h1v h2v hev h1v' h2v' hev'
      cases d with
      | Seconds n =>
        simp [hus, h1, h2, he, lt_t_spec, ha1, ha2, hae, dur]
        split_ifs <;> simp_all [timesOf, leaseTimes, Option.map_map]
      | Infinity =>
        cases r1 <;> cases r2 <;>
          simp [hus, h1, h2, he, lt_t_spec, ha1, ha2, hae, dur, timesOf, leaseTimes, haev] <;>
          (try split_ifs) <;> simp_all [timesOf, leaseTimes, Option.map_map]

/-! ## Whose acknowledgment it is -/

theorem w32_beq (x y : U32) : (w32 x == w32 y) = decide (x = y) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  exact w32_eq_iff x y

/-- `ack_for` is `ackFor` for a DHCPACK whose 'yiaddr' is `yiaddr` and
whose server identifier is `sid` (RFC 2131 sections 3.1, 3.2, 4.4.5). -/
theorem ack_for_spec {msg : Received B → DhcpEngineSpec.Message} {c : DhcpEngineSpec.ClientConfig}
    {s : Client B OFFERS OUT} {a : DhcpEngineSpec.ClientState}
    (h : Related msg c s a) (hi : Inv msg c s a) (m : DhcpEngineSpec.Message) (yiaddr : U32)
    (sid : Option U32) (hack : m.msgType = .ack) (hy : m.yiaddr = w32 yiaddr)
    (hs : m.serverId = sid.map w32) :
    Client.ack_for inst cl s yiaddr sid = ok (DhcpEngineSpec.ackFor a m) := by
  have hchosen := hi.chosen
  obtain ⟨xs, -, rfl⟩ := h.queue
  have his : ∀ x, is sid x = ok (some (w32 x) == m.serverId) := by
    intro x
    rw [hs]
    cases sid with
    | none => rfl
    | some y =>
      simp only [is, Option.map_some]
      rw [show (some (w32 x) == some (w32 y)) = (w32 x == w32 y) from rfl, w32_beq]
      congr 1
      exact decide_eq_decide.mpr eq_comm
  unfold DhcpEngineSpec.ackFor Client.ack_for
  simp only [hack, beq_self_eq_true, Bool.true_and, view, hy]
  cases hp : s.phase <;> simp only [phase]
  · cases ho : s.chosen with
    | none => rfl
    | some o =>
      have hf := hchosen o ho
      simp only [his, bind_ok, Option.map_some, Option.any_some]
      rw [hf.server, hf.yiaddr, w32_beq]
  · cases hl : s.lease with
    | none => rfl
    | some l =>
      simp only [his, bind_ok, Option.map_some, Option.any_some, lease, configuration_address,
        w32_beq]
  · cases hl : s.lease with
    | none => rfl
    | some l =>
      simp only [Option.map_some, Option.any_some, lease, configuration_address, w32_beq]
  · cases hl : s.remembered with
    | none => rfl
    | some l =>
      simp only [Option.map_some, Option.any_some, lease, configuration_address, w32_beq]

end Client

end DhcpClient

#print axioms DhcpClient.facts_spec
#print axioms DhcpClient.times_spec
#print axioms DhcpClient.ack_for_spec
