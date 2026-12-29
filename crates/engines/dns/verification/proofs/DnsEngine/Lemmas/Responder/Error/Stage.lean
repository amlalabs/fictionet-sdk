import FictionetEngineDns
import DnsEngine.Record.Responder.Arena
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Codec.Span
import DnsEngine.Effect.Responder.Names.Copy
import DnsEngine.Effect.Responder.Read.DnssecOk
import DnsEngine.Effect.Responder.Write.Stage
import DnsEngine.Effect.Responder.Write.StageOpt
import DnsEngine.Effect.Responder.Write.Put
import DnsEngine.Effect.Responder.Write.Row
import DnsEngine.Effect.Responder.Write.RecordSize
import DnsEngine.Effect.Responder.Write.SectionSize

/-! # The OPT record of an error reply

What the calls `finish` makes for a header-only reply with OPT do, each read
through its effect lemma, on lawful arenas:

* `copy_root`, `stage_root`: the root octet staged at the front of the stage.
* `ttl_spec`, `stage_opt_root`: `stage_opt` on an empty reply makes the OPT
  record `optRecord`: owner the root octet, the server's payload size, the
  RCODE's upper bits, VERSION 0, the query's DO and no option.
* `put_first_row`: `put` of a record at row 0 of the sections arena.
* `section_size_zero`, `section_size_opt`: the size of no records, and of that
  OPT record (11 octets). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResponderError

variable {M Z R B O S X : Type}

/-- `copy` of the one root octet into the front of `st`. -/
theorem copy_root (st : Slice Std.U8) (h : 1 ≤ st.length) :
    ∃ st1, responder.names.copy (Array.to_slice (Array.make 1#usize [0#u8])) 0#usize 1#usize st
        0#usize = ok (true, st1) ∧ st1.length = st.length ∧ st1.val = st.val.set 0 0#u8 := by
  have h0 : (0 : Nat) < st.val.length := by simp [Slice.length] at h; omega
  have hset : (st.set 0#usize 0#u8).val = st.val.set 0 0#u8 := by simp [Slice.set_val_eq]
  refine ⟨st.set 0#usize 0#u8, ?_, by simp, hset⟩
  rw [DnsEffect.Responder.Names.copy_effect]
  refine .copied (by simp [Array.to_slice]) (by simpa using h) ?_
  rw [hset]
  cases hs : st.val with
  | nil => rw [hs] at h0; simp at h0
  | cons y ys => simp [DnsEffect.Responder.Names.copied, Array.to_slice]

/-- What `stage` of the root octet leaves: the stage arena `t`, read as
`st1`, of `st`'s length, with the root octet at its front. -/
structure StageRoot (MI : responder.Memory M Z R B O S X) (srv : responder.Server M Z R B O S X)
    (reply : responder.write.Reply) (st : Slice Std.U8) (t : S) (st1 : Slice Std.U8) : Prop where
  run : responder.write.Server.stage MI srv reply
      (Array.to_slice (Array.make 1#usize [0#u8])) 0#usize 1#usize =
      ok (some 0#usize, { srv with arenas := { srv.arenas with stage := t } },
        { reply with staged := 1#usize })
  view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref t = ok st1
  len_eq : st1.length = st.length
  val_eq : st1.val = st.val.set 0 0#u8

/-- `stage` of the root octet at the front of an empty stage. -/
theorem stage_root (MI : responder.Memory M Z R B O S X) (self : responder.Server M Z R B O S X)
    (reply : responder.write.Reply) (st : Slice Std.U8)
    (hlaw : DnsResponderArena.Lawful MI.coreconvertAsRefSelf_StageSliceU8Inst
      MI.coreconvertAsMutSelf_StageSliceU8Inst)
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref self.arenas.stage = ok st)
    (hlen : 1 ≤ st.length) (hstg : reply.staged = 0#usize) :
    ∃ t st1, StageRoot MI self reply st t st1 := by
  obtain ⟨s, back, hLw1⟩ := hlaw self.arenas.stage; have hm := hLw1.as_mut; have hr := hLw1.as_ref; have hb := hLw1.write_back
  rw [hst, ok.injEq] at hr
  subst hr
  obtain ⟨st1, hc, hl1, hv1⟩ := copy_root st hlen
  refine ⟨back st1, st1, { run := ?_, view := hb st1 hl1, len_eq := hl1, val_eq := hv1 }⟩
  have hgrown : (1#usize : Std.Usize).val = reply.staged.val + (1#usize : Std.Usize).val := by
    rw [hstg]; rfl
  have hrun := (DnsEffect.Responder.Write.stage_effect MI self reply _ 0#usize 1#usize _ _ _).mpr
    (.copied hm (by rw [hstg]; exact hc) hgrown)
  rw [hstg] at hrun
  exact hrun

/-- The shifts `stage_opt` makes of the RCODE: its upper bits `i1`, moved to
the top octet as `t`, and `t` with DO set. -/
structure TtlBits (rcode : Std.U16) (i1 t : Std.U32) : Prop where
  shift : UScalar.cast .U32 rcode >>> 4#i32 = ok i1
  shl : i1 <<< 24#i32 = ok t
  val : t.val = rcode.val / 16 * 2 ^ 24
  or_val : (t ||| 32768#u32).val = t.val + 2 ^ 15

/-- The TTL field `stage_opt` writes: the RCODE's upper bits (at most one here)
in the top octet, and DO in bit 15. -/
theorem ttl_spec (rcode : Std.U16) (hrc : rcode.val ≤ 16) :
    ∃ i1 t : Std.U32, TtlBits rcode i1 t := by
  have hcast : (UScalar.cast .U32 rcode).val = rcode.val := by scalar_tac
  obtain ⟨i1, hi1, hi1v, -⟩ := DnsEffect.Lib.ok_of_spec
    (UScalar.ShiftRight_IScalar_spec (x := UScalar.cast .U32 rcode) (y := 4#i32) (by decide) (by decide))
  obtain ⟨t, ht, htv, -⟩ := DnsEffect.Lib.ok_of_spec (UScalar.ShiftLeft_IScalar_spec
    (x := i1) (y := 24#i32) (size := UScalar.size .U32) (by decide) (by decide) rfl)
  have hi1v' : i1.val = rcode.val / 16 := by
    rw [hi1v, hcast, Nat.shiftRight_eq_div_pow]; rfl
  have hsize : UScalar.size .U32 = 2 ^ 32 := by rw [UScalar.size_def]; decide
  have htv' : t.val = rcode.val / 16 * 2 ^ 24 := by
    rw [htv, hsize, Nat.shiftLeft_eq, hi1v', show (24#i32).toNat = 24 by decide]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨i1, t, { shift := hi1, shl := ht, val := htv', or_val := ?_ }⟩
  rw [UScalar.val_or, htv', show (32768#u32).val = 32768 from rfl]
  have hsh : rcode.val / 16 * 2 ^ 24 = (rcode.val / 16) <<< 24 := by rw [Nat.shiftLeft_eq]
  rw [hsh, ← Nat.shiftLeft_add_eq_or_of_lt (by norm_num : 32768 < 2 ^ 24)]
  norm_num

/-- The OPT record `stage_opt` makes when nothing was staged before: owner the
root octet at stage offset 0, no option. -/
def optRecord (payload : Std.U16) (ttl : Std.U32) : fictionet_proto_dns.dns_message.Record :=
  { fictionet_proto_dns.dns_message.Record.EMPTY with
    «name».wire.start := 0#usize, «name».wire.«end» := 1#usize, kind := 41#u16, «class» := payload,
    ttl := ttl, data.start := 1#usize, data.«end» := 1#usize }

/-- `stage_opt` on a reply with nothing staged and no Blocked error: the OPT
record owned by the root octet at the front of the stage, with the offered
payload size, the RCODE's upper bits, VERSION 0, the query's DO and no option. -/
structure StageOptRoot (MI : responder.Memory M Z R B O S X) (s0 : responder.Server M Z R B O S X)
    (Q : responder.read.Query) (reply : responder.write.Reply) (st : Slice Std.U8) : Type where
  stage : S
  st1 : Slice Std.U8
  dnssec_ok : Bool
  ttl : Std.U32
  ok_eq : responder.write.Server.stage_opt MI s0 Q reply =
    ok (some (optRecord s0.config.udp_payload ttl),
      { s0 with arenas := { s0.arenas with stage := stage } },
      { reply with staged := 1#usize })
  ttl_val : ttl.val = reply.rcode.val / 16 * 2 ^ 24 + (if dnssec_ok then 2 ^ 15 else 0)
  do_eq : dnssec_ok = (match Q.opt with
    | none => false
    | some o => (o.ttl.val / 2 ^ 15 % 2 == 1))
  stage_ref : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref stage = ok st1
  len_eq : st1.length = st.length
  val_eq : st1.val = st.val.set 0 0#u8

theorem stage_opt_root (MI : responder.Memory M Z R B O S X) (self : responder.Server M Z R B O S X)
    (Q : responder.read.Query) (reply : responder.write.Reply) (st : Slice Std.U8)
    (hlaw : DnsResponderArena.Lawful MI.coreconvertAsRefSelf_StageSliceU8Inst
      MI.coreconvertAsMutSelf_StageSliceU8Inst)
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref self.arenas.stage = ok st)
    (hlen : 1 ≤ st.length) (hstg : reply.staged = 0#usize) (hblk : reply.blocked = false)
    (hrc : reply.rcode.val ≤ 16) :
    Nonempty (StageOptRoot MI self Q reply st) := by
  obtain ⟨t, st1, hsr⟩ := stage_root MI self reply st hlaw hst hlen hstg
  have hs := hsr.run; have ht := hsr.view; have hl := hsr.len_eq; have hv := hsr.val_eq
  obtain ⟨i1, t0, htb⟩ := ttl_spec reply.rcode hrc
  have ht0v := htb.val; have horv := htb.or_val
  -- The DO bit the query set (RFC 3225 3).
  obtain ⟨d, hdo, hd⟩ : ∃ d, DnsEffect.Responder.Write.DnssecOk Q d ∧ d = (match Q.opt with
      | none => false
      | some o => (o.ttl.val / 2 ^ 15 % 2 == 1)) := by
    cases hqo : Q.opt with
    | none => exact ⟨false, .absent hqo, rfl⟩
    | some o => exact ⟨_, .present hqo (DnsEffect.Responder.Read.dnssec_ok_eq o), rfl⟩
  have httl : (if d then t0 ||| 32768#u32 else t0).val =
      reply.rcode.val / 16 * 2 ^ 24 + (if d then 2 ^ 15 else 0) := by
    cases d <;> simp [ht0v, horv]
  refine ⟨{
    stage := t, st1 := st1, dnssec_ok := d, ttl := if d then t0 ||| 32768#u32 else t0,
    ok_eq := ?_, ttl_val := httl, do_eq := hd, stage_ref := ht, len_eq := hl, val_eq := hv }⟩
  refine (DnsEffect.Responder.Write.stage_opt_effect MI self Q reply _ _ _).mpr
    (.plain hs (by simpa using hblk) hdo ?_)
  have h16 : reply.rcode.val / 16 % 256 = reply.rcode.val / 16 := Nat.mod_eq_of_lt (by omega)
  refine
    { ownerStart := rfl, ownerEnd := (by simp [optRecord]), kind := rfl, payload := rfl,
      ttl := ?_, dataStart := rfl, dataEnd := (by simp [optRecord]) }
  change (if d then t0 ||| 32768#u32 else t0).val = _
  rw [httl, DnsEffect.Responder.Write.optTtl, h16]
  cases d <;> simp

/-- `put` of a record at row 0 of the sections arena. -/
theorem put_first_row (MI : responder.Memory M Z R B O S X) (self : responder.Server M Z R B O S X)
    (rec : fictionet_proto_dns.dns_message.Record) (rows : Slice fictionet_proto_dns.dns_message.Record)
    (hlaw : DnsResponderArena.Lawful MI.coreconvertAsRefSelf_SectionsSliceRecordInst
      MI.coreconvertAsMutSelf_SectionsSliceRecordInst)
    (hr : MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref self.arenas.sections = ok rows)
    (hlen : 1 ≤ rows.length) :
    ∃ t, responder.write.Server.put MI self 0#usize rec =
        ok (true, { self with arenas := { self.arenas with sections := t } }) ∧
      MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref t = ok (rows.set 0#usize rec) := by
  obtain ⟨s, back, hLw2⟩ := hlaw self.arenas.sections; have hm := hLw2.as_mut; have hr' := hLw2.as_ref; have hb := hLw2.write_back
  rw [hr, ok.injEq] at hr'
  subst hr'
  refine ⟨back (rows.set 0#usize rec), ?_, hb _ (by simp)⟩
  exact (DnsEffect.Responder.Write.put_effect MI self 0#usize rec true _).mpr
    (.stored hm (by change 0 < rows.length; omega))

theorem sat_eq (x y z : Std.Usize) (h : x.val + y.val = z.val) :
    core.num.Usize.saturating_add x y = z := by
  apply UScalar.eq_of_val_eq
  rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq, h]
  have := z.hBounds; scalar_tac

/-- The size of no records. -/
theorem section_size_zero (MI : responder.Memory M Z R B O S X) (self : responder.Server M Z R B O S X)
    (reply : responder.write.Reply) :
    responder.write.Server.section_size MI self reply 0#usize 0#usize = ok 0#usize :=
  (DnsEffect.Responder.Write.section_size_effect MI self reply 0#usize 0#usize 0#usize).mpr
    (.done (le_refl _))

/-- The size of the OPT record `stage_opt` makes, at row 0: 11 octets. -/
theorem section_size_opt (MI : responder.Memory M Z R B O S X) (self : responder.Server M Z R B O S X)
    (reply : responder.write.Reply) (rows : Slice fictionet_proto_dns.dns_message.Record)
    (rec : fictionet_proto_dns.dns_message.Record)
    (hr : MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref self.arenas.sections = ok rows)
    (h0 : 0 < rows.val.length) (hrow : rows.val[0]'h0 = rec)
    (hn : rec.name.wire = { fictionet_codec.parse.Span.EMPTY with
                            start := 0#usize, «end» := 1#usize })
    (hd : rec.data = { fictionet_codec.parse.Span.EMPTY with start := 1#usize, «end» := 1#usize }) :
    responder.write.Server.section_size MI self reply 0#usize 1#usize = ok 11#usize := by
  have hrowok : responder.write.Server.row MI self 0#usize = ok rec := by
    rw [DnsEffect.Responder.Write.row_of_lt MI hr (n := 0#usize) (by change 0 < rows.val.length; exact h0)]
    exact congrArg ok hrow
  have hsz : responder.write.record_size rec = ok 11#usize := by
    have ha := DnsEffect.Codec.span_len_eq rec.name.wire
    have hb := DnsEffect.Codec.span_len_eq rec.data
    have h := (DnsEffect.Responder.Write.record_size_effect rec _).mpr (.sized ha hb)
    rw [h]
    congr 1
    apply UScalar.eq_of_val_eq
    have hm : (11 : Nat) ≤ Usize.max := by scalar_tac
    rw [DnsEffect.Responder.Write.record_size_val ha hb h, DnsEffect.Codec.spanLen_val,
      DnsEffect.Codec.spanLen_val, hn, hd]
    simp
    omega
  have h3 : core.num.Usize.saturating_add 0#usize 11#usize = 11#usize := sat_eq _ _ _ (by simp)
  have h4 : (1#usize : Std.Usize).val = (0#usize : Std.Usize).val + 1 := rfl
  rw [DnsEffect.Responder.Write.section_size_effect]
  refine .step (by simp) hrowok hsz h4 ?_
  rw [h3]
  exact .done (le_refl _)

end DnsResponderError
