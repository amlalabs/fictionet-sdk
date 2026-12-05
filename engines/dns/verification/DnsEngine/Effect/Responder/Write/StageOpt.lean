import FictionetEngineDns

/-! # `Server::stage_opt`, the one place proofs read it

`stage_opt` stages the OPT record of a reply (RFC 6891 section 6.1.2): its
owner, the root (one zero octet, `rootOctet`), and for a blocked reply the
EDE option "Blocked" (RFC 8914 section 4.16, `edeBlocked`) as its data. It
answers the record, or none when either does not fit the stage: TYPE 41,
CLASS our UDP payload size, TTL the reply's extended RCODE and the DO bit
the query set (`optTtl`). `stage_opt_effect` states each outcome as
`StageOptRun`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Responder.Write

private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem bind_eq_ok {α β : Type} {m : Result α} {f : α → Result β} {y : β} :
    Aeneas.Std.bind m f = ok y ↔ ∃ x, m = ok x ∧ f x = ok y := by
  constructor
  · intro h
    cases hm : m with
    | ret x => rw [hm, bind_ok] at h; exact ⟨x, rfl, h⟩
    | vis e k =>
      rw [hm, bind_vis] at h
      have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
      rw [← h] at h1; simp at h1
    | div =>
      rw [hm, bind_div] at h
      have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
      rw [← h] at h1; simp at h1
  · rintro ⟨x, hm, hf⟩
    rw [hm, bind_ok, hf]

private theorem add_iff (a b r : Std.Usize) : a + b = ok r ↔ r.val = a.val + b.val := by
  constructor
  · intro e
    have h := UScalar.add_equiv a b
    rw [e] at h
    simp at h
    exact h.2.1
  · intro e
    obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := b) (by scalar_tac))
    rw [hz, UScalar.eq_of_val_eq (show z.val = r.val by omega)]

/-- The OPT record's owner: the root, one zero octet. -/
def rootOctet : Slice Std.U8 := Array.to_slice (Array.make 1#usize [0#u8])

/-- The EDE option "Blocked" a blocked reply's OPT record carries. -/
def edeBlocked : Slice Std.U8 := Array.to_slice responder.write.EDE_BLOCKED

theorem edeBlocked_len : (Slice.len edeBlocked).val = 6 := by
  unfold edeBlocked responder.write.EDE_BLOCKED
  rfl

/-- Whether the query set the DO bit: false without OPT, else `Opt::dnssec_ok`. -/
inductive DnssecOk (query : responder.read.Query) : Bool → Prop
  | absent (none : query.opt = none) : DnssecOk query false
  | present {opt : responder.read.Opt} {d : Bool} (some : query.opt = some opt)
      (read : responder.read.Opt.dnssec_ok opt = ok d) : DnssecOk query d

private theorem dnssec_iff (query : responder.read.Query) (d : Bool) :
    (match query.opt with
      | none => ok false
      | some opt => responder.read.Opt.dnssec_ok opt) = ok d ↔ DnssecOk query d := by
  cases h : query.opt with
  | none =>
    simp only [ok.injEq]
    constructor
    · intro e; subst e; exact .absent h
    · intro w
      cases w with
      | absent _ => rfl
      | present some _ => rw [h] at some; cases some
  | some opt =>
    simp only
    constructor
    · intro e; exact .present h e
    · intro w
      cases w with
      | absent none => rw [h] at none; cases none
      | present some read =>
        rw [h, Option.some.injEq] at some
        subst some
        exact read

/-- The OPT record's TTL: the extended RCODE (the reply RCODE's high bits)
in the top octet, and the DO bit (bit 15) when the query set it. -/
def optTtl (rcode : Std.U16) (dnssec : Bool) : Nat :=
  rcode.val / 16 % 256 * 2 ^ 24 + (if dnssec then 32768 else 0)

private theorem ttl_of (rcode : Std.U16) (d : Bool) {i2 ttl ttl1 : Std.U32}
    (h1 : UScalar.cast .U32 rcode >>> 4#i32 = ok i2) (h2 : i2 <<< 24#i32 = ok ttl)
    (h3 : (if d = true then ok (ttl ||| 32768#u32) else ok ttl) = ok ttl1) :
    ttl1.val = optTtl rcode d := by
  obtain ⟨a, ha, hav⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec
    (x := UScalar.cast .U32 rcode) (y := 4#i32) (by decide) (by decide))
  rw [h1, ok.injEq] at ha
  subst ha
  obtain ⟨b, hb, hbv⟩ := ok_of_spec (UScalar.ShiftLeft_IScalar_spec
    (x := i2) (y := 24#i32) (size := UScalar.size .U32) (by decide) (by decide) rfl)
  rw [h2, ok.injEq] at hb
  subst hb
  have hc : (UScalar.cast .U32 rcode).val = rcode.val := by scalar_tac
  have hsize : UScalar.size .U32 = 256 * 2 ^ 24 := by simp [U32.size, U32.numBits]
  have hi2 : i2.val = rcode.val / 16 := by
    rw [hav.1, hc, Nat.shiftRight_eq_div_pow]; rfl
  have httl : ttl.val = rcode.val / 16 % 256 * 2 ^ 24 := by
    rw [hbv.1, hi2, Nat.shiftLeft_eq, hsize]
    exact Nat.mul_mod_mul_right _ _ _
  cases d with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h3
    subst h3
    simp [optTtl, httl]
  | true =>
    simp only [↓reduceIte, ok.injEq] at h3
    subst h3
    rw [UScalar.val_or, httl]
    have hlow : (32768#u32 : Std.U32).val = 32768 := rfl
    rw [hlow, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (by omega : 32768 < 2 ^ 24),
      Nat.shiftLeft_eq]
    simp [optTtl]

/-- The OPT record `stage_opt` answers, field by field: owner `root` (one
octet), TYPE 41, CLASS `klass`, TTL `optTtl rcode dnssec`, data the `len`
octets at `data`. -/
structure OptRow (row : fictionet_proto_dns.dns_message.Record) (root data : Std.Usize)
    (len : Nat) (klass rcode : Std.U16) (dnssec : Bool) : Prop where
  ownerStart : row.name.wire.start = root
  ownerEnd : row.name.wire.end.val = root.val + 1
  kind : row.kind = 41#u16
  payload : row.class = klass
  ttl : row.ttl.val = optTtl rcode dnssec
  dataStart : row.data.start = data
  dataEnd : row.data.end.val = data.val + len

variable {M Z R B O S X : Type} (mem : responder.Memory M Z R B O S X)

/-- A run of `stage_opt`: none when the root or (for a blocked reply) the EDE
option cannot be staged; else the OPT record, its data the EDE option staged
at `at_` (blocked) or empty at the end of the stage. -/
inductive StageOptRun (s : responder.Server M Z R B O S X) (query : responder.read.Query)
    (reply : responder.write.Reply) :
    Option fictionet_proto_dns.dns_message.Record → responder.Server M Z R B O S X →
      responder.write.Reply → Prop
  | noRoot {s1 : responder.Server M Z R B O S X} {rp1 : responder.write.Reply}
      (stageRoot : responder.write.Server.stage mem s reply rootOctet 0#usize 1#usize =
        ok (none, s1, rp1)) :
      StageOptRun s query reply none s1 rp1
  | noCode {root : Std.Usize} {s1 s2 : responder.Server M Z R B O S X}
      {rp1 rp2 : responder.write.Reply}
      (stageRoot : responder.write.Server.stage mem s reply rootOctet 0#usize 1#usize =
        ok (some root, s1, rp1))
      (blocked : rp1.blocked = true)
      (stageCode : responder.write.Server.stage mem s1 rp1 edeBlocked 0#usize
        (Slice.len edeBlocked) = ok (none, s2, rp2)) :
      StageOptRun s query reply none s2 rp2
  | coded {root at_ : Std.Usize} {s1 s2 : responder.Server M Z R B O S X}
      {rp1 rp2 : responder.write.Reply} {d : Bool} {row : fictionet_proto_dns.dns_message.Record}
      (stageRoot : responder.write.Server.stage mem s reply rootOctet 0#usize 1#usize =
        ok (some root, s1, rp1))
      (blocked : rp1.blocked = true)
      (stageCode : responder.write.Server.stage mem s1 rp1 edeBlocked 0#usize
        (Slice.len edeBlocked) = ok (some at_, s2, rp2))
      (dnssec : DnssecOk query d)
      (opt : OptRow row root at_ (if rp2.blocked then 6 else 0) s2.config.udp_payload rp2.rcode d) :
      StageOptRun s query reply (some row) s2 rp2
  | plain {root : Std.Usize} {s1 : responder.Server M Z R B O S X} {rp1 : responder.write.Reply}
      {d : Bool} {row : fictionet_proto_dns.dns_message.Record}
      (stageRoot : responder.write.Server.stage mem s reply rootOctet 0#usize 1#usize =
        ok (some root, s1, rp1))
      (unblocked : rp1.blocked = false)
      (dnssec : DnssecOk query d)
      (opt : OptRow row root rp1.staged 0 s1.config.udp_payload rp1.rcode d) :
      StageOptRun s query reply (some row) s1 rp1

set_option hygiene false in
/-- Build the tail of `stage_opt` from the record's facts `dnssec` and `opt`
on the reply `rc`'s RCODE, after the EDE length is read. -/
local macro "build_tail" rc:term : tactic => `(tactic| (
  rw [bind_eq_ok]
  refine ⟨d, ?_, ?_⟩
  · cases dnssec with
    | absent hn => simp [hn]
    | present hs hr => simp [hs, hr]
  obtain ⟨i2, hi2, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec
    (x := UScalar.cast .U32 $rc) (y := 4#i32) (by decide) (by decide))
  rw [hi2, bind_ok]
  obtain ⟨ttl, httl, -⟩ := ok_of_spec (UScalar.ShiftLeft_IScalar_spec
    (x := i2) (y := 24#i32) (size := UScalar.size .U32) (by decide) (by decide) rfl)
  rw [httl, bind_ok]
  obtain ⟨ttl1, httl1⟩ : ∃ t, (if d = true then ok (ttl ||| 32768#u32) else ok ttl) = ok t := by
    cases d <;> simp
  rw [httl1, bind_ok]
  have hrt : row.ttl = ttl1 :=
    UScalar.eq_of_val_eq (opt.ttl.trans (ttl_of _ _ hi2 httl httl1).symm)
  rw [(add_iff _ 1#usize row.name.wire.end).mpr (by rw [opt.ownerEnd]; simp),
    bind_ok]))

set_option hygiene false in
/-- Read the tail of `stage_opt` (the EDE length, the DO bit, the TTL and the
record's spans) off `h`, leaving `hl`, `hd` and the record's facts. -/
local macro "read_tail" : tactic => `(tactic| (
  obtain ⟨len, hlen, h⟩ := bind_eq_ok.mp h
  obtain ⟨d, hd, h⟩ := bind_eq_ok.mp h
  obtain ⟨i2, hi2, h⟩ := bind_eq_ok.mp h
  obtain ⟨ttl, httl, h⟩ := bind_eq_ok.mp h
  obtain ⟨ttl1, httl1, h⟩ := bind_eq_ok.mp h
  obtain ⟨i3, hi3, h⟩ := bind_eq_ok.mp h
  obtain ⟨i4, hi4, h⟩ := bind_eq_ok.mp h
  rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h))

theorem stage_opt_to_run (s : responder.Server M Z R B O S X) (query : responder.read.Query)
    (reply : responder.write.Reply) (r : Option fictionet_proto_dns.dns_message.Record)
    (s' : responder.Server M Z R B O S X) (rp' : responder.write.Reply)
    (h : responder.write.Server.stage_opt mem s query reply = ok (r, s', rp')) :
    StageOptRun mem s query reply r s' rp' := by
  unfold responder.write.Server.stage_opt at h
  simp only [lift, bind_ok] at h
  obtain ⟨⟨o, s1, rp1⟩, hroot, h⟩ := bind_eq_ok.mp h
  simp only [uncurry_apply_pair] at h
  cases o with
  | none =>
    rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact .noRoot hroot
  | some root =>
    cases hb : rp1.blocked with
    | true =>
      simp only [hb, ↓reduceIte] at h
      obtain ⟨⟨o1, s2, rp2⟩, hcode, h⟩ := bind_eq_ok.mp h
      simp only [uncurry_apply_pair] at h
      cases o1 with
      | none =>
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact .noCode hroot hb hcode
      | some at_ =>
        read_tail
        have hl : len.val = (if rp2.blocked then 6 else 0) := by
          cases hb2 : rp2.blocked <;> simp only [hb2, Bool.false_eq_true, ↓reduceIte,
            ok.injEq] at hlen <;> subst hlen
          · rfl
          · exact edeBlocked_len
        exact .coded hroot hb hcode ((dnssec_iff _ _).mp hd)
          { ownerStart := rfl, ownerEnd := by simpa using (add_iff _ _ _).mp hi3, kind := rfl,
            payload := rfl, ttl := ttl_of _ _ hi2 httl httl1, dataStart := rfl,
            dataEnd := by rw [(add_iff _ _ _).mp hi4, hl] }
    | false =>
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      read_tail
      simp only [ok.injEq] at hlen
      subst hlen
      exact .plain hroot hb ((dnssec_iff _ _).mp hd)
        { ownerStart := rfl, ownerEnd := by simpa using (add_iff _ _ _).mp hi3, kind := rfl,
          payload := rfl, ttl := ttl_of _ _ hi2 httl httl1, dataStart := rfl,
          dataEnd := by simpa using (add_iff _ _ _).mp hi4 }

theorem stage_opt_of_run {s : responder.Server M Z R B O S X} {query : responder.read.Query}
    {reply : responder.write.Reply} {r : Option fictionet_proto_dns.dns_message.Record}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (run : StageOptRun mem s query reply r s' rp') :
    responder.write.Server.stage_opt mem s query reply = ok (r, s', rp') := by
  unfold responder.write.Server.stage_opt
  simp only [lift, bind_ok]
  cases run with
  | noRoot stageRoot =>
    rw [bind_eq_ok]
    exact ⟨_, stageRoot, by simp only [uncurry_apply_pair]⟩
  | noCode stageRoot blocked stageCode =>
    rw [bind_eq_ok]
    refine ⟨_, stageRoot, ?_⟩
    simp only [uncurry_apply_pair, blocked, ↓reduceIte]
    rw [bind_eq_ok]
    exact ⟨_, stageCode, by simp only [uncurry_apply_pair]⟩
  | @coded root at_ s1 s2 rp1 rp2 d row stageRoot blocked stageCode dnssec opt =>
    rw [bind_eq_ok]
    refine ⟨_, stageRoot, ?_⟩
    simp only [uncurry_apply_pair, blocked, ↓reduceIte]
    rw [bind_eq_ok]
    refine ⟨_, stageCode, ?_⟩
    simp only [uncurry_apply_pair]
    have e6 : (Slice.len (Array.to_slice responder.write.EDE_BLOCKED)).val = 6 := edeBlocked_len
    cases hb2 : rp'.blocked with
    | true =>
      simp only [hb2, ↓reduceIte, bind_ok] at opt ⊢
      build_tail rp'.rcode
      rw [(add_iff at_ _ row.data.end).mpr (by rw [opt.dataEnd, e6]), bind_ok]
      rw [← hrt, ← opt.ownerStart, ← opt.kind, ← opt.payload, ← opt.dataStart]
    | false =>
      simp only [hb2, Bool.false_eq_true, ↓reduceIte, bind_ok] at opt ⊢
      build_tail rp'.rcode
      rw [(add_iff at_ 0#usize row.data.end).mpr (by rw [opt.dataEnd]; rfl), bind_ok]
      rw [← hrt, ← opt.ownerStart, ← opt.kind, ← opt.payload, ← opt.dataStart]
  | @plain root s1 rp1 d row stageRoot unblocked dnssec opt =>
    rw [bind_eq_ok]
    refine ⟨_, stageRoot, ?_⟩
    simp only [uncurry_apply_pair, unblocked, Bool.false_eq_true, ↓reduceIte, bind_ok]
    build_tail rp'.rcode
    rw [(add_iff rp'.staged 0#usize row.data.end).mpr (by rw [opt.dataEnd]; rfl), bind_ok]
    rw [← hrt, ← opt.ownerStart, ← opt.kind, ← opt.payload, ← opt.dataStart]

/-- The effect lemma of `Server::stage_opt`. -/
theorem stage_opt_effect (s : responder.Server M Z R B O S X) (query : responder.read.Query)
    (reply : responder.write.Reply) (r : Option fictionet_proto_dns.dns_message.Record)
    (s' : responder.Server M Z R B O S X) (rp' : responder.write.Reply) :
    responder.write.Server.stage_opt mem s query reply = ok (r, s', rp') ↔
      StageOptRun mem s query reply r s' rp' :=
  ⟨stage_opt_to_run mem s query reply r s' rp', stage_opt_of_run mem⟩

end DnsEffect.Responder.Write
