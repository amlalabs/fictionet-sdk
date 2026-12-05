import FictionetEngineDns
import DnsEngine.Effect.Encoder.Fields
import Dns.Facts.ProtoSpec
import DnsEncoder
import DnsEngine.Record.Responder.Arena
import DnsEngine.Record.Responder.Frame
import DnsEngine.Effect.Responder.Names
import DnsEngine.Record.Responder.Message
import DnsEngine.Effect.Responder.Write.Flags
import DnsEngine.Effect.Responder.Write.Empty
import DnsEngine.Effect.Responder.Write.Stage
import DnsEngine.Effect.Responder.Write.Put
import DnsEngine.Effect.Responder.Write.Row
import DnsEngine.Effect.Responder.Write.RecordSize
import DnsEngine.Effect.Responder.Write.SectionSize
import DnsEngine.Effect.Responder.Names.Copy
import DnsEngine.Effect.Codec.Span
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Responder.Read.DnssecOk
import DnsEngine.Effect.Responder.Write.StageOpt
import DnsEngine.Effect.Responder.Write.Emit
import DnsEngine.Effect.Responder.Write.Finish
import DnsEngine.Effect.Responder.Write.HeadSize
import DnsEngine.Effect.Responder.Write.Records
import DnsEngine.Effect.Responder.Write.Additional

/-! # The responder's error replies

`responder::write::Server::finish` on a reply that carries only a header (and
OPT when the query had one) writes the encoding of a message with that RCODE.

* `flag_*`: the flag word `responder::write::Server::flags` builds, read as the
  spec reads a header (RFC 1035 4.1.1).
* `emit_spec`: `emit` of a reply with no question, answer or authority records
  writes `Dns.Encode.message` of the message the borrowed fields stand for,
  through `DnsEncoder.emitter_rfc`.
* `finish_header_only_rfc`: `finish` on `Reply::empty` with an RCODE the
  sender rules allow replies, and what it writes decodes (`Dns.decode`) to a
  response with that RCODE (RFC 1035 4.1.1, RFC 6891 6.1.3), the query's ID and
  OPCODE, no question, answer or authority records, OPT exactly when the reply
  carries one, and `Dns.SenderRules`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResponderError

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {M Z R B O S X : Type}

/-! ## The flag word -/

/-- The flag word `flags` builds with AA and TC clear: QR, the query's OPCODE,
RD and CD, and the RCODE's low four bits. -/
def flagWord (q r : Nat) : Nat :=
  (((32768 ||| (q &&& 30720)) ||| (q &&& 256)) ||| (q &&& 16)) ||| (r &&& 15)

private theorem low16 (x : Nat) : x % 16 &&& 15 = x % 16 := by
  have := Nat.and_two_pow_sub_one_eq_mod (x % 16) 4
  simpa using this

private theorem low2 (x : Nat) : x % 2 &&& 1 = x % 2 := by
  simp

private theorem low8 (x : Nat) : x % 8 &&& 1 = x % 2 := by
  simp

theorem flag_qr (q r : Nat) : flagWord q r / 2 ^ 15 % 2 ^ 1 = 1 := by
  unfold flagWord
  simp only [Nat.or_div_two_pow, Nat.and_div_two_pow, Nat.or_mod_two_pow, Nat.and_mod_two_pow]
  norm_num

theorem flag_opcode (q r : Nat) : flagWord q r / 2 ^ 11 % 2 ^ 4 = q / 2 ^ 11 % 2 ^ 4 := by
  unfold flagWord
  simp only [Nat.or_div_two_pow, Nat.and_div_two_pow, Nat.or_mod_two_pow, Nat.and_mod_two_pow]
  norm_num [low16]

theorem flag_aa (q r : Nat) : flagWord q r / 2 ^ 10 % 2 ^ 1 = 0 := by
  unfold flagWord
  simp only [Nat.or_div_two_pow, Nat.and_div_two_pow, Nat.or_mod_two_pow, Nat.and_mod_two_pow]
  norm_num

theorem flag_tc (q r : Nat) : flagWord q r / 2 ^ 9 % 2 ^ 1 = 0 := by
  unfold flagWord
  simp only [Nat.or_div_two_pow, Nat.and_div_two_pow, Nat.or_mod_two_pow, Nat.and_mod_two_pow]
  norm_num

theorem flag_rd (q r : Nat) : flagWord q r / 2 ^ 8 % 2 ^ 1 = q / 2 ^ 8 % 2 ^ 1 := by
  unfold flagWord
  simp only [Nat.or_div_two_pow, Nat.and_div_two_pow, Nat.or_mod_two_pow, Nat.and_mod_two_pow]
  norm_num [low2]

theorem flag_ra (q r : Nat) : flagWord q r / 2 ^ 7 % 2 ^ 1 = 0 := by
  unfold flagWord
  simp only [Nat.or_div_two_pow, Nat.and_div_two_pow, Nat.or_mod_two_pow, Nat.and_mod_two_pow]
  norm_num

theorem flag_z (q r : Nat) : flagWord q r / 2 ^ 4 % 2 ^ 3 = q / 2 ^ 4 % 2 ^ 1 := by
  unfold flagWord
  simp only [Nat.or_div_two_pow, Nat.and_div_two_pow, Nat.or_mod_two_pow, Nat.and_mod_two_pow]
  norm_num [low2, low8]

theorem flag_rcode (q r : Nat) : flagWord q r % 2 ^ 4 = r % 2 ^ 4 := by
  unfold flagWord
  simp only [Nat.or_mod_two_pow, Nat.and_mod_two_pow]
  norm_num [low16]

private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

/-- `flags` with AA and TC clear is `flagWord`. -/
theorem flags_spec (MI : responder.Memory M Z R B O S X)
    (Q : responder.read.Query) (reply : responder.write.Reply) (haa : reply.aa = false) :
    ∃ F, responder.write.Server.flags MI Q reply false = ok F ∧
      F.val = flagWord Q.flags.val reply.rcode.val := by
  obtain ⟨F, hF, hFv⟩ := ok_of_spec (DnsEffect.Responder.Write.flags_spec MI Q reply false)
  refine ⟨F, hF, ?_⟩
  rw [hFv, haa]
  simp [DnsEffect.Responder.Write.flagsVal, flagWord]

/-! ## The header the spec reads from the ID and the flag word -/

private theorem toNat_byte (v : Nat) : (v % 256).toUInt8.toNat = v % 256 := by
  simp [Nat.toUInt8, UInt8.toNat_ofNat]

/-- The header the spec reads from `id` and `F` (RFC 1035 4.1.1). -/
structure HeaderOf (id F : Nat) : Prop where
  id_val : (Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 F)).id.val = id
  qr : (Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 F)).qr = (F / 2 ^ 15 % 2 ^ 1 == 1)
  opcode_val : (Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 F)).opcode.val = F / 2 ^ 11 % 2 ^ 4
  aa : (Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 F)).aa = (F / 2 ^ 10 % 2 ^ 1 == 1)
  tc : (Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 F)).tc = (F / 2 ^ 9 % 2 ^ 1 == 1)
  rd : (Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 F)).rd = (F / 2 ^ 8 % 2 ^ 1 == 1)
  ra : (Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 F)).ra = (F / 2 ^ 7 % 2 ^ 1 == 1)
  z_val : (Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 F)).z.val = F / 2 ^ 4 % 2 ^ 3
  rcode_val : (Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 F)).rcode.val = F % 2 ^ 4

theorem header_of (id F : Nat) (hid : id < 2 ^ 16) (hF : F < 2 ^ 16) :
    HeaderOf id F := by
  refine {
    id_val := ?_, qr := ?_, opcode_val := ?_, aa := ?_, tc := ?_, rd := ?_, ra := ?_, z_val := ?_, rcode_val := ?_ }
  all_goals
    simp only [Dns.decodeHeader, Dns.beBytes, Dns.octet, Dns.be16, Dns.slice, Dns.beNat, Dns.bits,
      List.nil_append, List.cons_append, List.singleton_append]
    simp [toNat_byte, Nat.toUInt8, UInt8.toNat_ofNat]
    try omega

/-! ## Small steps -/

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

/-- `limit` is at least 512 on every channel. -/
theorem limit_ge (on : responder.Transport) (Q : responder.read.Query) (own : Std.U16) :
    ∃ l, responder.write.limit on Q own = ok l ∧ 512 ≤ l.val := by
  obtain ⟨l, hl, hv⟩ := DnsResponderNames.limit_rfc on Q own
  refine ⟨l, hl, ?_⟩
  rw [hv]
  have hudp : Dns.udpMaxPayload = 65527 := by unfold Dns.udpMaxPayload; norm_num
  have htcp : Dns.tcpMessageLimit = 65535 := by unfold Dns.tcpMessageLimit; norm_num
  cases on <;> cases Q.opt <;> simp [hudp, htcp]

/-! ## The OPT record -/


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
  obtain ⟨i1, hi1, hi1v, -⟩ := ok_of_spec
    (UScalar.ShiftRight_IScalar_spec (x := UScalar.cast .U32 rcode) (y := 4#i32) (by decide) (by decide))
  obtain ⟨t, ht, htv, -⟩ := ok_of_spec (UScalar.ShiftLeft_IScalar_spec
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
  { responder.write.EMPTY with
    «name».wire.start := 0#usize, «name».wire.«end» := 1#usize, kind := 41#u16, «class» := payload,
    ttl := ttl, data.start := 1#usize, data.«end» := 1#usize }

/-- `stage_opt` on a reply with nothing staged and no Blocked error: the OPT
record owned by the root octet at the front of the stage, with the offered
payload size, the RCODE's upper bits, VERSION 0, the query's DO and no option. -/
structure StageOptSpecOut (MI : responder.Memory M Z R B O S X) (s0 : responder.Server M Z R B O S X)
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

theorem stage_opt_spec (MI : responder.Memory M Z R B O S X) (self : responder.Server M Z R B O S X)
    (Q : responder.read.Query) (reply : responder.write.Reply) (st : Slice Std.U8)
    (hlaw : DnsResponderArena.Lawful MI.coreconvertAsRefSelf_StageSliceU8Inst
      MI.coreconvertAsMutSelf_StageSliceU8Inst)
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref self.arenas.stage = ok st)
    (hlen : 1 ≤ st.length) (hstg : reply.staged = 0#usize) (hblk : reply.blocked = false)
    (hrc : reply.rcode.val ≤ 16) :
    Nonempty (StageOptSpecOut MI self Q reply st) := by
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
theorem put_spec (MI : responder.Memory M Z R B O S X) (self : responder.Server M Z R B O S X)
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

/-! ## Encoding -/

/-- The message a reply with no question, answer or authority records stands
for: the header the spec reads from the ID and the flag word, and the
additional records. -/
def headerOnly (id F : Nat) (adds : List Dns.AdditionalRecord) : Dns.Message :=
  { header := Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 F)
    question := [], answer := [], authority := [], additional := adds }

/-- What `emit` of a header-only reply leaves: the reply `n` octets long,
the scratch arena `sc'`, and `out'` beginning with the reply's encoding. -/
structure EmitOut (MI : responder.Memory M Z R B O S X) (srv : responder.Server M Z R B O S X)
    (Q : responder.read.Query) (reply : responder.write.Reply) (count : Std.Usize) (out : Slice Std.U8)
    (adds : List Dns.AdditionalRecord) (n : Std.Usize) (sc' : fictionet_proto_dns.dns_message.Scratch)
    (out' : Slice Std.U8) : Prop where
  run : responder.write.Server.emit MI srv Q reply false count out =
    ok (.Reply n, { srv with scratch := sc' }, out')
  len : n.val = (Dns.Encode.message (headerOnly Q.id.val (flagWord Q.flags.val reply.rcode.val) adds)).length
  take : (out'.val.map (fun x : Std.U8 => UInt8.ofBitVec x.bv)).take n.val =
    Dns.Encode.message (headerOnly Q.id.val (flagWord Q.flags.val reply.rcode.val) adds)
  out_len : out'.length = out.length

/-- `emit` of a reply with no question, answer or authority records writes the
uncompressed encoding of the message its fields stand for, when that message
is within the field limits and meets the sender rules and `out` holds it. -/
theorem emit_spec (MI : responder.Memory M Z R B O S X) (self : responder.Server M Z R B O S X)
    (Q : responder.read.Query) (reply : responder.write.Reply) (count : Std.Usize)
    (out : Slice Std.U8) (st : Slice Std.U8) (rows : Slice fictionet_proto_dns.dns_message.Record)
    (bytes : Slice Std.U8) (adds : List Dns.AdditionalRecord)
    (hecho : reply.echo = false) (han : reply.answers = 0#usize) (hns : reply.authorities = 0#usize)
    (haa : reply.aa = false)
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref self.arenas.stage = ok st)
    (hstg : reply.staged.val ≤ st.length) (hmax : st.length + 65600 ≤ Usize.max)
    (hrows : MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref self.arenas.sections = ok rows)
    (hcnt : count.val ≤ rows.length)
    (hbytes : bytes.val = st.val.take reply.staged.val)
    (hadd : List.Forall₂ (DnsEncAccept.AMean bytes) (rows.val.take count.val) adds)
    (hfits : Dns.Wire.MessageFits (headerOnly Q.id.val (flagWord Q.flags.val reply.rcode.val) adds) ∧
      Dns.SenderRules (headerOnly Q.id.val (flagWord Q.flags.val reply.rcode.val) adds))
    (hout : (Dns.Encode.message (headerOnly Q.id.val (flagWord Q.flags.val reply.rcode.val) adds)).length
      ≤ out.length)
    (hout' : out.length + 65600 ≤ Usize.max) :
    ∃ n sc' out', EmitOut MI self Q reply count out adds n sc' out' := by
  obtain ⟨F, hF, hFv⟩ := flags_spec MI Q reply haa
  have hbl : bytes.length ≤ st.length := by
    change bytes.val.length ≤ st.val.length
    rw [hbytes, List.length_take]; omega
  -- Every message `emit` can hand the encoder stands for `headerOnly`, over `bytes`.
  have hmean : ∀ (qs : Slice fictionet_proto_dns.dns_message.Question)
      (msg : fictionet_proto_dns.dns_message.Message) (staged : Slice Std.U8),
      DnsEffect.Responder.Write.Questions reply qs →
      DnsEffect.Responder.Write.Sections Q F qs rows reply count msg →
      staged.val = st.val.slice 0 reply.staged.val →
      staged = bytes ∧
        DnsEncAccept.Mean msg bytes (headerOnly Q.id.val (flagWord Q.flags.val reply.rcode.val) adds) := by
    intro qs msg staged hQ hM hs
    have hqs : qs.val = [] := by
      cases hQ with
      | echoed echo => rw [hecho] at echo; cases echo
      | silent _ empty => exact empty
    refine ⟨Slice.ext _ _ (by rw [hs, hbytes]; simp [List.slice]), DnsEncoderFields.mean_iff.mpr
      { header := by simp [headerOnly, hM.id, hM.flags, hFv], questions := ?_, answers := ?_
        authorities := ?_, additionals := ?_ }⟩
    · rw [hM.questions, hqs]; simp [headerOnly]
    · rw [hM.answers, han]; simp [headerOnly, List.slice]
    · rw [hM.authorities, han, hns]; simp [headerOnly, List.slice]
    · rw [hM.additionals, han, hns]; simpa [headerOnly, List.slice] using hadd
  -- The encoder on such a message.
  have hencode : ∀ (qs : Slice fictionet_proto_dns.dns_message.Question)
      (msg : fictionet_proto_dns.dns_message.Message) (staged : Slice Std.U8),
      DnsEffect.Responder.Write.Questions reply qs →
      DnsEffect.Responder.Write.Sections Q F qs rows reply count msg →
      staged.val = st.val.slice 0 reply.staged.val →
      ∃ w sc', fictionet_proto_dns.dns_message.Message.emitter msg staged self.scratch =
          ok (.Ok w, sc') ∧
        ∃ (n : Std.Usize) (w' : fictionet_proto_dns.dns_message.WriteMessage) (out' : Slice Std.U8),
          DnsEncoderFields.EmitWrites (headerOnly Q.id.val (flagWord Q.flags.val reply.rcode.val) adds)
            w out n w' out' := by
    intro qs msg staged hQ hM hs
    obtain ⟨e, hm⟩ := hmean qs msg staged hQ hM hs
    subst e
    have hmf := DnsEncoderFields.mean_iff.mp hm
    obtain ⟨res, sc', hem, hres⟩ : ∃ res sc', fictionet_proto_dns.dns_message.Message.emitter msg
        staged self.scratch = ok (res, sc') ∧
        DnsEncoderFields.Emitted (headerOnly Q.id.val (flagWord Q.flags.val reply.rcode.val) adds) res :=
      (DnsEncoder.emitter_rfc msg
      staged self.scratch (headerOnly Q.id.val (flagWord Q.flags.val reply.rcode.val) adds)
      (by omega) hmf.header hmf.questions hmf.answers hmf.authorities
      (hmf.additionals.imp (fun r a h => by cases a <;> exact h))).imp fun res =>
        Exists.imp fun sc' he => ⟨he.1, DnsEncoderFields.emitted_of he.2⟩
    cases hres with
    | refused no => exact absurd hfits no
    | @wrote w _ _ writes =>
      refine ⟨w, sc', hem, writes out hout hout'⟩
  obtain ⟨⟨res, s', out'⟩, he⟩ := DnsEffect.Responder.Write.emit_ends MI hst hrows hcnt hstg
    (by rw [han, hns]; simp) hF (fun qs msg staged hQ hM hs => by
      obtain ⟨w, sc', hem, _hr1⟩ := hencode qs msg staged hQ hM hs
      obtain ⟨n, w', o', wr⟩ := _hr1
      exact ⟨_, sc', hem, fun w1 hw1 => by cases hw1; exact ⟨_, wr.run⟩⟩)
  cases (DnsEffect.Responder.Write.emit_effect MI self Q reply false count out res s' out').mp he with
  | unfit stageView rowsView sum over =>
    have e1 := DnsEffect.Lib.ok_inj (stageView.symm.trans hst)
    have e2 := DnsEffect.Lib.ok_inj (rowsView.symm.trans hrows)
    subst e1 e2
    rw [han, hns] at sum
    exfalso; simp at sum; omega
  | refused stageView rowsView sum rowsFit stageFit sectionsFit flags questions message
      stagedOctets encode =>
    have e1 := DnsEffect.Lib.ok_inj (stageView.symm.trans hst)
    have e2 := DnsEffect.Lib.ok_inj (rowsView.symm.trans hrows)
    have e3 := DnsEffect.Lib.ok_inj (flags.symm.trans hF)
    subst e1 e2 e3
    obtain ⟨w, sc', hem, -⟩ := hencode _ _ _ questions message stagedOctets
    rw [encode] at hem
    simp at hem
  | @encoded stage staged rows' n f qs msg writer writer' scratch length done o2 stageView
      rowsView sum rowsFit stageFit sectionsFit flags questions message stagedOctets encode
      write =>
    have e1 := DnsEffect.Lib.ok_inj (stageView.symm.trans hst)
    have e2 := DnsEffect.Lib.ok_inj (rowsView.symm.trans hrows)
    have e3 := DnsEffect.Lib.ok_inj (flags.symm.trans hF)
    subst e1 e2 e3
    obtain ⟨w, sc', hem, _hr1⟩ := hencode _ _ _ questions message stagedOctets
    rw [encode, ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at hem
    obtain ⟨rfl, rfl⟩ := hem
    obtain ⟨k, w', o', wr⟩ := _hr1
    have h2 := write.symm.trans wr.run
    simp only [ok.injEq, Prod.mk.injEq] at h2
    obtain ⟨⟨hlk, hd⟩, -, ho⟩ := h2
    rw [← hlk, ← ho] at wr
    exact ⟨length, scratch, _,
      { run := (by rw [he, hd]; simp), len := wr.len, take := wr.take, out_len := wr.same_len }⟩

/-! ## The message is within the limits and meets the sender rules -/

/-- The additional section: OPT or nothing. -/
def addsOf : Option Dns.Opt → List Dns.AdditionalRecord
  | none => []
  | some o => [.opt o]

theorem fits_header_only (id F : Nat) (oo : Option Dns.Opt)
    (ho : ∀ o, oo = some o → o.z.val = 0 ∧ o.options = [])
    (hz : (headerOnly id F (addsOf oo)).header.z.val < 4)
    (hrc : (headerOnly id F (addsOf oo)).rcode ≤ Dns.Rcode.baseLimit (headerOnly id F (addsOf oo)).header.qr ∨
      ((headerOnly id F (addsOf oo)).header.qr = true ∧ (headerOnly id F (addsOf oo)).rcode = 9) ∨
      ((headerOnly id F (addsOf oo)).header.qr = true ∧
        (headerOnly id F (addsOf oo)).rcode = Dns.Rcode.badVers ∧
        (headerOnly id F (addsOf oo)).opt?.isSome)) :
    Dns.Wire.MessageFits (headerOnly id F (addsOf oo)) ∧
      Dns.SenderRules (headerOnly id F (addsOf oo)) := by
  constructor
  · cases oo with
    | none =>
      simp [Dns.Wire.MessageFits, headerOnly, addsOf, Dns.optCount, Dns.CountsFit]
    | some o =>
      obtain ⟨-, hopts⟩ := ho o rfl
      simp [Dns.Wire.MessageFits, headerOnly, addsOf, Dns.optCount, Dns.CountsFit, Dns.Wire.AddFits,
        Dns.Wire.OptFits, hopts]
  · refine ⟨hz, hrc, ?_⟩
    and_intros
    all_goals cases oo
    all_goals simp [headerOnly, addsOf, Dns.Message.records, Dns.Message.additionalRRs,
      Dns.Message.opt?]
    all_goals first
      | exact (ho _ rfl).1
      | (obtain ⟨h1, h2⟩ := ho _ rfl
         exact ⟨Fin.ext h1, by simp [h2]⟩)
      | (intro op hop; simp [(ho _ rfl).2] at hop)
      | (intro pre x post h ht
         have hx : x ∈ pre ++ x :: post := by simp
         rw [← h] at hx
         simp at hx
         subst hx
         simp [Dns.isTsigOrSig0] at ht)

/-! ## The reply decodes to a response with the RCODE -/

theorem flagWord_lt (q r : Nat) : flagWord q r < 2 ^ 16 := by
  unfold flagWord
  refine Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (by norm_num)
    (Nat.and_lt_two_pow _ (by norm_num))) (Nat.and_lt_two_pow _ (by norm_num)))
    (Nat.and_lt_two_pow _ (by norm_num))) (Nat.and_lt_two_pow _ (by norm_num))

/-- The message a header-only reply stands for meets the field limits and the
sender rules, and its header and RCODE are the ones the reply sets. -/
structure HeaderOnlyMessage (Q : responder.read.Query) (rcode : Std.U16) (oo : Option Dns.Opt) : Prop where
  fits : Dns.Wire.MessageFits (headerOnly Q.id.val (flagWord Q.flags.val rcode.val) (addsOf oo))
  sender_rules : Dns.SenderRules (headerOnly Q.id.val (flagWord Q.flags.val rcode.val) (addsOf oo))
  rcode_val : (headerOnly Q.id.val (flagWord Q.flags.val rcode.val) (addsOf oo)).rcode = rcode.val
  qr : (headerOnly Q.id.val (flagWord Q.flags.val rcode.val) (addsOf oo)).header.qr = true
  id_val : (headerOnly Q.id.val (flagWord Q.flags.val rcode.val) (addsOf oo)).header.id.val = Q.id.val
  opcode_val : (headerOnly Q.id.val (flagWord Q.flags.val rcode.val) (addsOf oo)).header.opcode.val =
    Q.flags.val / 2048 % 16
  aa : (headerOnly Q.id.val (flagWord Q.flags.val rcode.val) (addsOf oo)).header.aa = false
  tc : (headerOnly Q.id.val (flagWord Q.flags.val rcode.val) (addsOf oo)).header.tc = false
  ra : (headerOnly Q.id.val (flagWord Q.flags.val rcode.val) (addsOf oo)).header.ra = false
  rd : (headerOnly Q.id.val (flagWord Q.flags.val rcode.val) (addsOf oo)).header.rd =
    (Q.flags.val / 256 % 2 == 1)
  opt_present : (headerOnly Q.id.val (flagWord Q.flags.val rcode.val) (addsOf oo)).opt?.isSome = oo.isSome

theorem header_only_message (Q : responder.read.Query) (rcode : Std.U16) (oo : Option Dns.Opt)
    (hext : ∀ o, oo = some o → o.extendedRcode.val = rcode.val / 16 ∧ o.z.val = 0 ∧ o.options = [])
    (hrc : rcode.val ≤ Dns.Rcode.yxDomain ∨ rcode.val = 9 ∨
      (rcode.val = Dns.Rcode.badVers ∧ oo.isSome = true)) :
    HeaderOnlyMessage Q rcode oo := by
  have hid : Q.id.val < 2 ^ 16 := by scalar_tac
  have _hho := header_of Q.id.val (flagWord Q.flags.val rcode.val) hid (flagWord_lt _ _)
  have h_id := _hho.id_val; have h_qr := _hho.qr; have h_op := _hho.opcode_val
  have h_aa := _hho.aa; have h_tc := _hho.tc; have h_rd := _hho.rd; have h_ra := _hho.ra
  have h_z := _hho.z_val; have h_rc := _hho.rcode_val
  have fqr := flag_qr Q.flags.val rcode.val
  have fop := flag_opcode Q.flags.val rcode.val
  have faa := flag_aa Q.flags.val rcode.val
  have ftc := flag_tc Q.flags.val rcode.val
  have frd := flag_rd Q.flags.val rcode.val
  have fra := flag_ra Q.flags.val rcode.val
  have fz := flag_z Q.flags.val rcode.val
  have frc := flag_rcode Q.flags.val rcode.val
  have hyx : Dns.Rcode.yxDomain = 6 := rfl
  have hbv : Dns.Rcode.badVers = 16 := rfl
  have hqr : (headerOnly Q.id.val (flagWord Q.flags.val rcode.val) (addsOf oo)).header.qr = true := by
    simp only [headerOnly, h_qr, fqr]; rfl
  have hopt : (headerOnly Q.id.val (flagWord Q.flags.val rcode.val) (addsOf oo)).opt? = oo := by
    cases oo <;> simp [headerOnly, addsOf, Dns.Message.opt?]
  have hrcv : (headerOnly Q.id.val (flagWord Q.flags.val rcode.val) (addsOf oo)).rcode = rcode.val := by
    unfold Dns.Message.rcode
    rw [hopt]
    cases oo with
    | none =>
      simp only [headerOnly, h_rc, frc]
      simp at hrc
      omega
    | some o =>
      obtain ⟨he, -, -⟩ := hext o rfl
      simp only [headerOnly, h_rc, frc, he]
      omega
  have hz : (headerOnly Q.id.val (flagWord Q.flags.val rcode.val) (addsOf oo)).header.z.val < 4 := by
    simp only [headerOnly, h_z, fz]
    omega
  have hsr : (headerOnly Q.id.val (flagWord Q.flags.val rcode.val) (addsOf oo)).rcode ≤
        Dns.Rcode.baseLimit (headerOnly Q.id.val (flagWord Q.flags.val rcode.val) (addsOf oo)).header.qr ∨
      ((headerOnly Q.id.val (flagWord Q.flags.val rcode.val) (addsOf oo)).header.qr = true ∧
        (headerOnly Q.id.val (flagWord Q.flags.val rcode.val) (addsOf oo)).rcode = 9) ∨
      ((headerOnly Q.id.val (flagWord Q.flags.val rcode.val) (addsOf oo)).header.qr = true ∧
        (headerOnly Q.id.val (flagWord Q.flags.val rcode.val) (addsOf oo)).rcode = Dns.Rcode.badVers ∧
        (headerOnly Q.id.val (flagWord Q.flags.val rcode.val) (addsOf oo)).opt?.isSome) := by
    rw [hqr, hrcv, hopt]
    simp only [Dns.Rcode.baseLimit, ↓reduceIte, true_and]
    exact hrc
  obtain ⟨hfits, hsend⟩ := fits_header_only Q.id.val (flagWord Q.flags.val rcode.val) oo
    (fun o ho => ⟨(hext o ho).2.1, (hext o ho).2.2⟩) hz hsr
  refine {
    fits := hfits, sender_rules := hsend, rcode_val := hrcv, qr := hqr,
    id_val := ?_, opcode_val := ?_, aa := ?_, tc := ?_, ra := ?_, rd := ?_,
    opt_present := by rw [hopt] }
  · simp only [headerOnly, h_id]
  · simp only [headerOnly, h_op, fop]; omega
  · simp only [headerOnly, h_aa, faa]; rfl
  · simp only [headerOnly, h_tc, ftc]; rfl
  · simp only [headerOnly, h_ra, fra]; rfl
  · simp only [headerOnly, h_rd, frd]; norm_num

/-- The OPT record `o` of a header-only reply to `Q`: the server's UDP payload,
the RCODE's upper bits, VERSION 0, Z 0, no options, and DO as the query's. -/
structure HeaderOnlyOpt (srv : responder.Server M Z R B O S X) (Q : responder.read.Query) (rcode : Std.U16)
    (o : Dns.Opt) : Prop where
  payload : o.udpPayloadSize.val = srv.config.udp_payload.val
  ext_rcode : o.extendedRcode.val = rcode.val / 16
  version : o.version.val = 0
  z : o.z.val = 0
  options : o.options = []
  dnssec_ok : o.dnssecOk = (match Q.opt with
    | none => false
    | some op => (op.ttl.val / 2 ^ 15 % 2 == 1))

/-- The message `r` a header-only reply of `length` octets in `out'` stands
for, with the OPT `oo`: its encoding is those octets, it fits, and its OPT is
`HeaderOnlyOpt`. -/
structure HeaderOnlyForm (srv : responder.Server M Z R B O S X) (Q : responder.read.Query) (rcode : Std.U16)
    (length : Std.Usize) (out' : Slice Std.U8) (r : Dns.Message) (oo : Option Dns.Opt) : Prop where
  msg : r = headerOnly Q.id.val (flagWord Q.flags.val rcode.val) (addsOf oo)
  size : length.val = (Dns.Encode.message r).length
  bytes : (out'.val.map (fun x : Std.U8 => UInt8.ofBitVec x.bv)).take length.val = Dns.Encode.message r
  fits : Dns.Wire.MessageFits r
  opt : ∀ o, oo = some o → HeaderOnlyOpt srv Q rcode o

/-- What the first `length` octets of `out'` decode to: a response `r` with
the RCODE, the query's ID, OPCODE and RD, AA, TC and RA clear, no question,
answer or authority record, OPT exactly when `b`, meeting the sender rules. -/
structure HeaderOnlyReply (srv : responder.Server M Z R B O S X) (Q : responder.read.Query) (rcode : Std.U16)
    (b : Bool) (length : Std.Usize) (out' : Slice Std.U8) (r : Dns.Message) : Prop where
  decode : Dns.decode ((out'.val.map (fun x : Std.U8 => UInt8.ofBitVec x.bv)).take length.val) = .ok r
  rcode_val : r.rcode = rcode.val
  qr : r.header.qr = true
  id_val : r.header.id.val = Q.id.val
  opcode_val : r.header.opcode.val = Q.flags.val / 2048 % 16
  aa : r.header.aa = false
  tc : r.header.tc = false
  ra : r.header.ra = false
  rd : r.header.rd = (Q.flags.val / 256 % 2 == 1)
  question : r.question = []
  answer : r.answer = []
  authority : r.authority = []
  opt : r.opt?.isSome = b
  sender : Dns.SenderRules r
  form : ∃ oo, HeaderOnlyForm srv Q rcode length out' r oo

/-- What `finish` on `Reply::empty b` with `rcode` does: replies with `length`
octets in `out'`, which stand for `HeaderOnlyReply`, `out'` as long as `out`,
the server changed in its frame only. -/
structure HeaderOnlyOut (MI : responder.Memory M Z R B O S X) (srv : responder.Server M Z R B O S X)
    (Q : responder.read.Query) (b : Bool) (r0 : responder.write.Reply) (rcode : Std.U16)
    (on : responder.Transport) (out : Slice Std.U8) (length : Std.Usize)
    (srv' : responder.Server M Z R B O S X) (out' : Slice Std.U8) : Prop where
  finish : responder.write.Server.finish MI srv Q { r0 with rcode := rcode } on out =
    ok (.Reply length, srv', out')
  reply : ∃ r, HeaderOnlyReply srv Q rcode b length out' r
  out_len : out'.length = out.length
  frame : DnsResponderBare.Frame MI srv srv'

/-- RFC 1035 4.1.1, RFC 6891 6.1.3: `finish` on `Reply::empty` (OPT exactly
when `b`) with an RCODE the sender rules allow on a response (at most
YXDOMAIN, NOTAUTH, or BADVERS with OPT) replies, whatever the channel, into
any `out` of at least 512 octets, and what it writes decodes to a response with
that RCODE, the query's ID, OPCODE and RD, AA, TC and RA clear, no question,
answer or authority record, OPT exactly when `b`, meeting `Dns.SenderRules`.
The arenas are lawful, the stage holds at least the root octet and the
sections arena at least the OPT record (as `Server::new` makes them). -/
theorem finish_header_only_rfc (MI : responder.Memory M Z R B O S X)
    (self : responder.Server M Z R B O S X) (Q : responder.read.Query) (b : Bool)
    (r0 : responder.write.Reply) (rcode : Std.U16) (on : responder.Transport) (out : Slice Std.U8)
    (hr0 : responder.write.Reply.empty b = ok r0)
    (hlaw : DnsResponderArena.MemoryLawful MI)
    (hstage : ∃ s, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref self.arenas.stage = ok s ∧
      1 ≤ s.length ∧ s.length + 65600 ≤ Usize.max)
    (hsect : ∃ s, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref self.arenas.sections = ok s ∧
      1 ≤ s.length)
    (hrc : rcode.val ≤ Dns.Rcode.yxDomain ∨ rcode.val = 9 ∨
      (rcode.val = Dns.Rcode.badVers ∧ b = true))
    (hout : 512 ≤ out.length) (hout' : out.length + 65600 ≤ Usize.max) :
    ∃ length self' out', HeaderOnlyOut MI self Q b r0 rcode on out length self' out' := by
  have hls := hlaw.stage; have hlx := hlaw.sections
  obtain ⟨st, hst, hst1, hstm⟩ := hstage
  obtain ⟨rows, hrows, hrows1⟩ := hsect
  have hE := (DnsEffect.Responder.Write.empty_effect b r0).mp hr0
  have hr0_aa : r0.aa = false := hE.aa
  have hr0_echo : r0.echo = false := hE.echo
  have hr0_ans : r0.answers = 0#usize := hE.answers
  have hr0_auth : r0.authorities = 0#usize := hE.authorities
  have hr0_opt : r0.opt = b := hE.opt
  have hr0_glue : r0.glue = 0#usize := hE.glue
  have hr0_extra : r0.extra = 0#usize := hE.extra
  have hr0_blocked : r0.blocked = false := hE.blocked
  have hr0_staged : r0.staged = 0#usize := hE.staged
  obtain ⟨room, hroom, hroom512⟩ := limit_ge on Q self.config.udp_payload
  have hyx : Dns.Rcode.yxDomain = 6 := rfl
  have hbv : Dns.Rcode.badVers = 16 := rfl
  have hrc16 : rcode.val ≤ 16 := by omega
  have h120 : core.num.Usize.saturating_add 12#usize 0#usize = 12#usize := sat_eq _ _ _ (by simp)
  have h1211 : core.num.Usize.saturating_add 12#usize 11#usize = 23#usize := sat_eq _ _ _ (by simp)
  cases b with
  | false =>
    -- No OPT: the header alone.
    have hm := header_only_message Q rcode none (fun o h => by cases h) (by simpa using hrc)
    have hfits := hm.fits; have hsend := hm.sender_rules; have hrcv := hm.rcode_val; have hqr := hm.qr
    have hid := hm.id_val; have hop := hm.opcode_val; have haa := hm.aa; have htc := hm.tc
    have hra := hm.ra; have hrd := hm.rd; have hopt := hm.opt_present
    have hlen : (Dns.Encode.message (headerOnly Q.id.val (flagWord Q.flags.val rcode.val)
        (addsOf none))).length = 12 := by
      simp [Dns.Encode.message, Dns.Encode.header, headerOnly, addsOf, Dns.Wire.length_beBytes]
    obtain ⟨n, sc', out', hEo⟩ := emit_spec MI self Q { r0 with rcode := rcode }
      0#usize out st rows (Slice.new Std.U8) (addsOf none) hr0_echo hr0_ans hr0_auth hr0_aa hst
      (by simp [hr0_staged]) hstm hrows (by simp) (by simp [hr0_staged]) (by simp [addsOf])
      ⟨hfits, hsend⟩ (by rw [hlen]; omega) hout'
    have he := hEo.run; have hn := hEo.len; have htake := hEo.take; have hol := hEo.out_len
    have hform0 : HeaderOnlyForm self Q rcode n out'
        (headerOnly Q.id.val (flagWord Q.flags.val rcode.val) (addsOf none)) none :=
      { msg := rfl
        size := hn
        bytes := htake
        fits := hfits
        opt := fun o h => by cases h }
    refine ⟨n, { self with
      arenas := { self.arenas with stage := self.arenas.stage, sections := self.arenas.sections },
      scratch := sc' }, out',
      { finish := ?finEq0, out_len := hol,
        reply := ⟨headerOnly Q.id.val (flagWord Q.flags.val rcode.val) (addsOf none),
          { decode := ?decOk0, rcode_val := hrcv, qr := hqr, id_val := hid, opcode_val := hop, aa := haa, tc := htc,
            ra := hra, rd := hrd, question := rfl, answer := rfl, authority := rfl,
            opt := by simpa using hopt, sender := hsend,
            form := ⟨none, hform0⟩ }⟩,
        frame := ⟨self.arenas.stage, self.arenas.sections, sc',
          { eq := rfl, stage := fun st h => ⟨st, h, rfl⟩, sections := fun rs h => ⟨rs, h, rfl⟩ }⟩ }⟩
    case finEq0 =>
      have hle : (12#usize : Std.Usize) ≤ room := by scalar_tac
      have measured : DnsEffect.Responder.Write.Measured MI self Q { r0 with rcode := rcode } on
          room 12#usize 0#usize 0#usize :=
        { limit := hroom
          head := (DnsEffect.Responder.Write.head_size_effect MI _ _ _).mpr
            (by simp [DnsEffect.Responder.Write.headSize, hr0_echo])
          records := (DnsEffect.Responder.Write.records_effect _ _).mpr
            ⟨0#usize, (DnsEffect.Responder.Write.additional_effect _ _).mpr
              (by simp [DnsEffect.Responder.Write.additionalCount, hr0_opt, hr0_glue, hr0_extra]),
              by simp [hr0_ans, hr0_auth]⟩
          size := section_size_zero MI self _ }
      exact (DnsEffect.Responder.Write.finish_effect MI self Q _ on out _ _ _).mpr
        (.plain (by simp [hr0_opt]) (.whole measured (by rw [h120]; exact hle) he))
    case decOk0 =>
      rw [htake]
      exact Dns.Wire.decode_message false hfits
  | true =>
    -- OPT: staged, put at row 0, then the header and OPT.
    obtain ⟨_hso⟩ := stage_opt_spec MI self Q { r0 with rcode := rcode }
      st hls hst hst1 hr0_staged hr0_blocked hrc16
    let t := _hso.stage; let st1 := _hso.st1; let d := _hso.dnssec_ok; let ttl := _hso.ttl
    have hso := _hso.ok_eq; have httl := _hso.ttl_val; have hdo := _hso.do_eq
    have hst1' := _hso.stage_ref; have hl1 := _hso.len_eq; have hv1 := _hso.val_eq
    obtain ⟨t2, hput, hrows2⟩ := put_spec MI { self with arenas := { self.arenas with stage := t } }
      (optRecord self.config.udp_payload ttl) rows hlx hrows hrows1
    let o : Dns.Opt :=
      { udpPayloadSize := ⟨self.config.udp_payload.val, by scalar_tac⟩
        extendedRcode := ⟨rcode.val / 16, by omega⟩
        version := 0, dnssecOk := d, z := 0, options := [] }
    have hm := header_only_message Q rcode (some o) (fun o' h => by cases h; exact ⟨rfl, rfl, rfl⟩)
      (by simpa using hrc)
    have hfits := hm.fits; have hsend := hm.sender_rules; have hrcv := hm.rcode_val; have hqr := hm.qr
    have hid := hm.id_val; have hop := hm.opcode_val; have haa := hm.aa; have htc := hm.tc
    have hra := hm.ra; have hrd := hm.rd; have hopt := hm.opt_present
    have hlen : (Dns.Encode.message (headerOnly Q.id.val (flagWord Q.flags.val rcode.val)
        (addsOf (some o)))).length = 23 := by
      simp [Dns.Encode.message, Dns.Encode.header, Dns.Encode.additional, Dns.Encode.opt, headerOnly,
        addsOf, Dns.Wire.length_beBytes, o]
    have hrow0 : (rows.set 0#usize (optRecord self.config.udp_payload ttl)).val.take 1 =
        [optRecord self.config.udp_payload ttl] := by
      have h0 : 0 < rows.val.length := by simp [Slice.length] at hrows1; omega
      simp [Slice.set_val_eq]
      cases hr : rows.val with
      | nil => simp [hr] at h0
      | cons x xs => simp
    have hbytes0 : st1.val.take 1 = [0#u8] := by
      have h0 : 0 < st.val.length := by simp [Slice.length] at hst1; omega
      rw [hv1]
      cases hs : st.val with
      | nil => simp [hs] at h0
      | cons x xs => simp
    let bytes : Slice Std.U8 := Slice.from [0#u8] (by simp only [List.length_singleton]; scalar_tac)
    have hamean : DnsEncAccept.AMean bytes (optRecord self.config.udp_payload ttl) (.opt o) := by
      refine ⟨rfl, by simp [optRecord, bytes], ⟨Dns.suffixEntries [] [] ++ [(0, [])], ?_⟩, ?_⟩
      · simp [optRecord, bytes, DnsEncWalk.spec, Dns.decodeName, Dns.readLabels, Dns.octet,
          Dns.Name.wireLength]
        rfl
      refine ⟨rfl, ?_, ?_, ?_⟩
      · simp only [optRecord, o]; rw [httl]; cases hd : _hso.dnssec_ok <;> first | (simp [d, hd]; done) | (simp [d, hd]; omega)
      · simp only [optRecord, o]; rw [httl]; cases hd : _hso.dnssec_ok <;> simp [d, hd] <;> omega
      refine ⟨?_, ?_, by simp [optRecord], ?_⟩
      · simp only [optRecord, o]; rw [httl]; cases hd : _hso.dnssec_ok <;> simp [d, hd] <;> omega
      · simp only [optRecord, o]; rw [httl]; cases hd : _hso.dnssec_ok <;> simp [d, hd] <;> omega
      refine ⟨by simp [optRecord, bytes], ?_⟩
      simp [optRecord, o, Dns.decodeOptions]
    have hsec := section_size_opt MI
      { self with arenas := { self.arenas with stage := t, sections := t2 } }
      { r0 with rcode := rcode, staged := 1#usize }
      (rows.set 0#usize (optRecord self.config.udp_payload ttl)) (optRecord self.config.udp_payload ttl)
      hrows2 (by simp [Slice.length] at hrows1 ⊢; omega)
      (by simp) rfl rfl
    obtain ⟨n, sc', out', hEo⟩ := emit_spec MI
      { self with arenas := { self.arenas with stage := t, sections := t2 } } Q
      { r0 with rcode := rcode, staged := 1#usize }
      1#usize out st1 (rows.set 0#usize (optRecord self.config.udp_payload ttl)) bytes (addsOf (some o))
      hr0_echo hr0_ans hr0_auth hr0_aa hst1' (by rw [hl1]; simpa using hst1) (by rw [hl1]; exact hstm) hrows2 (by simp [Slice.length] at hrows1 ⊢; omega)
      (by simp [bytes, hbytes0])
      (by simp only [show (1#usize : Std.Usize).val = 1 from rfl]; rw [hrow0]
          exact List.Forall₂.cons hamean List.Forall₂.nil)
      ⟨hfits, hsend⟩ (by rw [hlen]; omega) hout'
    have he := hEo.run; have hn := hEo.len; have htake := hEo.take; have hol := hEo.out_len
    have hoptO : ∀ o', some o = some o' → HeaderOnlyOpt self Q rcode o' := by
      intro o' h
      cases h
      exact { payload := rfl, ext_rcode := rfl, version := rfl, z := rfl, options := rfl, dnssec_ok := hdo }
    have hstF : ∀ st', MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref self.arenas.stage = ok st' →
        ∃ st'', MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref t = ok st'' ∧ st''.length = st'.length := by
      intro st' h; rw [hst, ok.injEq] at h; subst h; exact ⟨st1, hst1', hl1⟩
    have hsecF : ∀ rs, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref self.arenas.sections = ok rs →
        ∃ rs', MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref t2 = ok rs' ∧ rs'.length = rs.length := by
      intro rs h; rw [hrows, ok.injEq] at h; subst h; exact ⟨_, hrows2, by simp⟩
    have hform1 : HeaderOnlyForm self Q rcode n out'
        (headerOnly Q.id.val (flagWord Q.flags.val rcode.val) (addsOf (some o))) (some o) :=
      { msg := rfl
        size := hn
        bytes := htake
        fits := hfits
        opt := hoptO }
    refine ⟨n, { self with arenas := { self.arenas with stage := t, sections := t2 }, scratch := sc' },
      out',
      { finish := ?finEq1, out_len := hol,
        reply := ⟨headerOnly Q.id.val (flagWord Q.flags.val rcode.val) (addsOf (some o)),
          { decode := ?decOk1, rcode_val := hrcv, qr := hqr, id_val := hid, opcode_val := hop, aa := haa, tc := htc,
            ra := hra, rd := hrd, question := rfl, answer := rfl, authority := rfl,
            opt := by simpa using hopt, sender := hsend,
            form := ⟨(some o), hform1⟩ }⟩,
        frame := ⟨t, t2, sc', { eq := rfl, stage := hstF, sections := hsecF }⟩ }⟩
    case finEq1 =>
      have hle : (23#usize : Std.Usize) ≤ room := by scalar_tac
      have measured : DnsEffect.Responder.Write.Measured MI
          { self with arenas := { self.arenas with stage := t, sections := t2 } } Q
          { r0 with rcode := rcode, staged := 1#usize } on room 12#usize 1#usize 11#usize :=
        { limit := hroom
          head := (DnsEffect.Responder.Write.head_size_effect MI _ _ _).mpr
            (by simp [DnsEffect.Responder.Write.headSize, hr0_echo])
          records := (DnsEffect.Responder.Write.records_effect _ _).mpr
            ⟨1#usize, (DnsEffect.Responder.Write.additional_effect _ _).mpr
              (by simp [DnsEffect.Responder.Write.additionalCount, hr0_opt, hr0_glue, hr0_extra]),
              by simp [hr0_ans, hr0_auth]⟩
          size := hsec }
      exact (DnsEffect.Responder.Write.finish_effect MI self Q _ on out _ _ _).mpr
        (.placed (base := 0#usize) (by simp [hr0_opt]) (by simp [hr0_ans, hr0_auth]) hso hput
          (.whole measured (by rw [h1211]; exact hle) he))
    case decOk1 =>
      rw [htake]
      exact Dns.Wire.decode_message false hfits

end DnsResponderError
