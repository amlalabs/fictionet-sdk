import FictionetProtoDns
import DnsProtoSpec
import DnsLiteral
import Library

/-! # Names keep their meaning when the emitter moves them

A name or RDATA name the caller supplies may end in a pointer, which means
an offset in the bytes it was borrowed from (RFC 1035 4.1.4). Copied into a
message in another order, the pointer names something else. The emitter
now writes every name through `Cursor`, one label (with its length octet)
or the root per step, so the output never holds such a pointer.

Over the translated Rust:
* `literal_spec`, `next_spec`: each span a cursor step gives is one label of
  1 to 63 octets with its length octet, or the root octet;
* `run_flat`: the spans of a whole name field are the uncompressed encoding
  `Name.flat` of a valid name;
* `run_relocates`: a receiver decodes those octets to that same name at
  every offset, whatever comes before and after and whatever prior names
  the message holds (`decodeName_flat`);
* `name_size_spec`: `name_size` (which `rdata_walk`, the RDLENGTH the
  writer sends, and `Name::emitter` use) succeeds only for such a run and
  gives the name's length;
* `pieces_name_spec`: each piece of the message writer's name step is one
  span holding the octets of one or more cursor steps in turn (the labels
  in line up to the next pointer go out together, `name_loop_spec`), so
  the pieces of a name field are its `Run`'s spans, joined.

Not covered here: that the name the cursor writes is the one `Name::labels`
reads from the borrowed bytes (the `Chains` shortcut over runs of
pointers), and the whole `WriteMessage::emit` loop. The Rust tests check
both against an independent decoder. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_dns

namespace DnsNameEmit

set_option linter.unusedSimpArgs false

abbrev Span := fictionet_codec.parse.Span

/-- A wire octet as the spec's `UInt8`. -/
def ofW (x : U8) : UInt8 := ⟨x.bv⟩

/-- The octets of `bytes` a span covers, as spec octets. -/
def spanBytes (bytes : Slice U8) (sp : Span) : Dns.Bytes :=
  ((bytes.val.drop sp.start.val).take (sp.end.val - sp.start.val)).map ofW

theorem get_u8 (bytes : Slice U8) (i : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8) bytes i =
      ok bytes.val[i.val]? := by
  simp [core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq]

theorem into_flaw (f : fictionet_codec.error.Flaw) :
    core.convert.IntoFrom.into dns_message.Error.Insts.CoreConvertFromFlaw f =
      ok (dns_message.Error.Shape f) := rfl

theorem u8_lt (b : U8) : b.val < 256 := by
  have := b.hmax
  simpa [UScalarTy.numBits] using this

private theorem low_six : ∀ n : Fin 256, n.val &&& 192 = 0 → n.val < 64 := by decide +kernel

/-- A length octet whose top two bits are clear is under 64 (RFC 1035 4.1.4). -/
theorem tag_lt_64 (tag : U8) (h : ¬(tag &&& 192#u8 != 0#u8) = true) : tag.val < 64 := by
  have hv : tag.val &&& 192 = 0 := by simpa using h
  exact low_six ⟨tag.val, u8_lt tag⟩ hv

theorem add_ok (a b : Usize) (h : a.val + b.val ≤ Usize.max) :
    ∃ z : Usize, a + b = ok z ∧ z.val = a.val + b.val := by
  obtain ⟨z, hz, hv⟩ := Library.ok_of_spec (Usize.add_spec (x := a) (y := b) h)
  exact ⟨z, hz, hv⟩

theorem sub_ok (a b : Usize) (h : b.val ≤ a.val) :
    ∃ z : Usize, a - b = ok z ∧ z.val = a.val - b.val := by
  obtain ⟨z, hz, hv, _⟩ := Library.ok_of_spec (Usize.sub_spec (x := a) (y := b) h)
  exact ⟨z, hz, hv⟩

theorem bind_ok_inv {α β : Type} {x : Result α} {f : α → Result β} {v : β}
    (h : x >>= f = ok v) : ∃ a, x = ok a ∧ f a = ok v := by
  rw [bind_tc_eq] at h
  cases x with
  | ret r => exact ⟨r, rfl, by simpa using h⟩
  | vis i k => rw [bind_vis] at h; exact absurd h vis_not_ok
  | div => rw [bind_div] at h; exact absurd h div_not_ok

/-! ## `Cursor::literal` -/

/-- Every span `Cursor::literal` gives is one label with its length octet,
or the root octet: never a pointer. The expanded size grows by the span's
length and stays at most 255. -/
theorem literal_spec {c c' : dns_message.Cursor} {bytes : Slice U8} {x : Option Span}
    (hs : c.size.val ≤ 255)
    (h : dns_message.Cursor.literal c bytes = ok (.Ok x, c')) :
    ∃ sp, x = some sp ∧
    ∃ l : Dns.Label, l.length < 64 ∧ spanBytes bytes sp = l.length.toUInt8 :: l ∧
      c'.size.val = c.size.val + l.length + 1 ∧ c'.size.val ≤ 255 ∧
      (l = [] → c'.done = true) ∧ (l ≠ [] → c'.done = c.done) := by
  simp only [dns_message.Cursor.literal, get_u8, into_flaw, bind_ok, lift] at h
  split at h
  · simp at h
  rename_i hlt
  split at h
  · simp at h
  rename_i tag hget
  split at h
  · simp at h
  rename_i htag
  have h64 := tag_lt_64 tag htag
  obtain ⟨width, hw, hwv⟩ := add_ok (core.convert.num.FromUsizeU8.from tag) 1#usize
    (by rw [core.convert.num.FromUsizeU8.from_val_eq]; scalar_tac)
  rw [core.convert.num.FromUsizeU8.from_val_eq] at hwv
  have hw1 : width.val = tag.val + 1 := by simpa using hwv
  simp only [hw, bind_ok] at h
  obtain ⟨room, hr, hrv⟩ := sub_ok c.limit c.at (by scalar_tac)
  simp only [hr, bind_ok] at h
  split at h
  · simp at h
  rename_i hfit
  have hat : c.at.val < bytes.val.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hget
    cases hget
  obtain ⟨inside, hi, hiv⟩ := sub_ok (Slice.len bytes) c.at (by simp; omega)
  simp only [hi, bind_ok] at h
  split at h
  · simp at h
  rename_i hfit1
  obtain ⟨left, hl, hlv⟩ := sub_ok 255#usize c.size (by simpa using hs)
  simp only [hl, bind_ok] at h
  split at h
  · simp at h
  rename_i hfit2
  obtain ⟨after, ha, hav⟩ := add_ok c.at width (by scalar_tac)
  obtain ⟨size, hz, hzv⟩ := add_ok c.size width (by scalar_tac)
  simp only [ha, hz, bind_ok] at h
  have hroom : width.val ≤ c.limit.val - c.at.val := by scalar_tac
  have hleft : width.val ≤ 255 - c.size.val := by scalar_tac
  have hin : c.at.val + width.val ≤ bytes.val.length := by
    have : width.val ≤ bytes.val.length - c.at.val := by simp at hiv; scalar_tac
    omega
  have htag : bytes.val[c.at.val] = tag := by
    rw [List.getElem?_eq_getElem hat] at hget
    exact Option.some.inj hget
  have hlen : (((bytes.val.drop (c.at.val + 1)).take tag.val).map ofW).length = tag.val := by
    simp; omega
  have hspan : ∀ e : Usize, e.val = c.at.val + width.val →
      spanBytes bytes { start := c.at, «end» := e } =
        tag.val.toUInt8 :: ((bytes.val.drop (c.at.val + 1)).take tag.val).map ofW := by
    intro e he
    simp only [spanBytes, he]
    rw [show c.at.val + width.val - c.at.val = tag.val + 1 by omega,
      List.drop_eq_getElem_cons hat, List.take_succ_cons, List.map_cons, htag]
    congr 1
    show (⟨tag.bv⟩ : UInt8) = tag.val.toUInt8
    apply UInt8.toNat_inj.mp
    simp [Nat.toUInt8, Nat.mod_eq_of_lt (u8_lt tag)]
  split at h
  · rename_i hzero
    have hz0 : tag.val = 0 := by rw [hzero]; rfl
    split at h <;>
    · simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨_, rfl, ((bytes.val.drop (c.at.val + 1)).take tag.val).map ofW,
        by omega, ?_, ?_, ?_, fun _ => rfl, fun hne => ?_⟩
      · rw [hlen]; exact hspan after hav
      · simp only [hlen]; omega
      · simp only; omega
      · exact absurd (List.length_eq_zero_iff.mp (by rw [hlen]; exact hz0)) hne
  · rename_i hnz
    have hz0 : tag.val ≠ 0 := by
      intro hv
      exact hnz (UScalar.eq_of_val_eq (by simpa using hv))
    simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨_, rfl, ((bytes.val.drop (c.at.val + 1)).take tag.val).map ofW,
      by omega, ?_, ?_, ?_, fun he => ?_, fun _ => rfl⟩
    · rw [hlen]; exact hspan after hav
    · simp only [hlen]; omega
    · simp only; omega
    · exact absurd (by rw [← hlen, he]; rfl) hz0


/-! ## `Cursor::jump` -/

/-- `Cursor::jump` moves only the cursor's place: the expanded size and
whether the root was given are unchanged. -/
theorem jump_keeps {c c1 : dns_message.Cursor} {bytes : Slice U8} {ch : dns_message.Chains}
    {r : core.result.Result Unit dns_message.Error}
    (h : dns_message.Cursor.jump c bytes ch = ok (r, c1)) :
    c1.size = c.size ∧ c1.done = c.done := by
  simp only [dns_message.Cursor.jump] at h
  repeat (first
    | (simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact ⟨rfl, rfl⟩)
    | (obtain ⟨_, _, h⟩ := bind_ok_inv h)
    | (split at h))

/-! ## `Cursor::next` -/

/-- With no pointer at `at`, `Cursor::jump` leaves the cursor as it is. -/
theorem jump_none {c : dns_message.Cursor} {bytes : Slice U8} {ch : dns_message.Chains}
    (hp : dns_message.pointer bytes c.at = ok none) :
    dns_message.Cursor.jump c bytes ch = ok (.Ok (), c) := by
  simp only [dns_message.Cursor.jump, hp, bind_ok]

/-- `Cursor::next` calls `jump` only when a pointer's tag is at `at`; with a
label there `jump` would leave the cursor as it is. So a step is the jump,
then the label or root it lands on, as when every step called `jump`. -/
theorem next_jump {c : dns_message.Cursor} {bytes : Slice U8} {ch : dns_message.Chains}
    (hd : c.done = false) :
    dns_message.Cursor.next c bytes ch = (do
      let (r, c1) ← dns_message.Cursor.jump c bytes ch
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        dns_message.Cursor.literal c1 bytes
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (Option fictionet_codec.parse.Span) (core.convert.FromSame
            dns_message.Error) residual
        ok (r1, c1)) := by
  have hnone : dns_message.pointer bytes c.at = ok none →
      dns_message.Cursor.literal c bytes = (do
        let (r, c1) ← dns_message.Cursor.jump c bytes ch
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          dns_message.Cursor.literal c1 bytes
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              (Option fictionet_codec.parse.Span) (core.convert.FromSame
              dns_message.Error) residual
          ok (r1, c1)) := by
    intro hp
    rw [jump_none hp]
    simp [Library.result_branch_ok]
  unfold dns_message.Cursor.next
  simp only [hd, Bool.false_eq_true, ↓reduceIte, get_u8, bind_ok]
  split
  · rename_i hg
    exact hnone (by simp [dns_message.pointer, get_u8, hg])
  · rename_i tag hg
    simp only [lift, bind_ok]
    split
    · rfl
    · rename_i hne
      exact hnone (by
        simp only [dns_message.pointer, get_u8, hg, lift, bind_ok, bne_iff_ne, ne_eq, hne,
          not_false_eq_true, ↓reduceIte])

theorem next_done {c : dns_message.Cursor} {bytes : Slice U8} {ch : dns_message.Chains}
    (hd : c.done = true) :
    dns_message.Cursor.next c bytes ch = ok (.Ok none, c) := by
  simp [dns_message.Cursor.next, hd]

/-- What one step of the cursor gives, once the root has not been given:
an error, or a span holding a label with its length octet or the root. -/
theorem next_spec {c c' : dns_message.Cursor} {bytes : Slice U8} {ch : dns_message.Chains}
    {x : Option Span} (hs : c.size.val ≤ 255)
    (h : dns_message.Cursor.next c bytes ch = ok (.Ok x, c')) :
    (c.done = true ∧ x = none ∧ c' = c) ∨
    (c.done = false ∧ ∃ sp, x = some sp ∧ ∃ l : Dns.Label, l.length < 64 ∧
      spanBytes bytes sp = l.length.toUInt8 :: l ∧
      c'.size.val = c.size.val + l.length + 1 ∧ c'.size.val ≤ 255 ∧
      (l = [] → c'.done = true) ∧ (l ≠ [] → c'.done = false)) := by
  cases hd : c.done
  case true =>
    rw [next_done hd] at h
    simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Or.inl ⟨rfl, rfl, rfl⟩
  rw [next_jump hd] at h
  obtain ⟨⟨r, c1⟩, hj, h⟩ := bind_ok_inv h
  obtain ⟨hsz, hdn⟩ := jump_keeps hj
  obtain ⟨cf, hb, h⟩ := bind_ok_inv h
  cases r with
  | Err e =>
    rw [Library.result_branch_err] at hb
    obtain rfl := Result.ok_injective hb
    simp only at h
    obtain ⟨r1, hr1, h⟩ := bind_ok_inv h
    rw [Library.result_residual_same] at hr1
    obtain rfl := Result.ok_injective hr1
    simp at h
  | Ok u =>
    rw [Library.result_branch_ok] at hb
    obtain rfl := Result.ok_injective hb
    simp only at h
    have hs1 : c1.size.val ≤ 255 := by rw [hsz]; exact hs
    obtain ⟨sp, rfl, l, hl, hspan, hsize, hmax, hroot, hlabel⟩ := literal_spec hs1 h
    refine Or.inr ⟨rfl, sp, rfl, l, hl, hspan, by rw [hsize, hsz], hmax, hroot,
      fun hne => by rw [hlabel hne, hdn, hd]⟩

/-! ## A whole name -/

/-- The spans one name field gives, step by step, until the root. -/
inductive Run (bytes : Slice U8) (ch : dns_message.Chains) :
    dns_message.Cursor → List Span → dns_message.Cursor → Prop
  | stop (c : dns_message.Cursor) : c.done = true → Run bytes ch c [] c
  | step (c : dns_message.Cursor) (sp : Span) (c1 : dns_message.Cursor) (sps : List Span)
      (c2 : dns_message.Cursor) :
      dns_message.Cursor.next c bytes ch = ok (.Ok (some sp), c1) →
      Run bytes ch c1 sps c2 → Run bytes ch c (sp :: sps) c2

/-- The octets one name field writes are the uncompressed encoding of a
valid name: labels of 1 to 63 octets, then the root, at most 255 octets
in all (RFC 1035 3.1, 2.3.4). No pointer is written. -/
theorem run_flat {bytes : Slice U8} {ch : dns_message.Chains} {c c2 : dns_message.Cursor}
    {sps : List Span} (hr : Run bytes ch c sps c2) :
    c.size.val ≤ 255 → c.done = false →
    ∃ nm : Dns.Name, (∀ l ∈ nm, Dns.Label.Valid l) ∧
      (sps.map (spanBytes bytes)).flatten = nm.flat ∧
      c2.size.val = c.size.val + nm.wireLength ∧ c2.size.val ≤ 255 := by
  induction hr with
  | stop c hd => intro _ hn; rw [hd] at hn; cases hn
  | step c sp c1 sps c2 hnext hrest ih =>
    intro hs hd
    rcases next_spec hs hnext with ⟨hd', _⟩ | ⟨_, sp', hsp, l, hl, hspan, hsize, hmax, hroot, hlabel⟩
    · rw [hd] at hd'; cases hd'
    cases hsp
    by_cases hle : l = []
    · subst hle
      have hd1 := hroot rfl
      cases hrest with
      | stop _ _ =>
        refine ⟨[], by simp, ?_, ?_, hmax⟩
        · simp [hspan, Dns.Name.flat]
        · simp only [Dns.Name.wireLength, List.foldr_nil]
          simpa using hsize
      | step _ sp2 c3 sps3 _ hnext2 _ =>
        rw [next_done hd1] at hnext2
        simp at hnext2
    · obtain ⟨nm, hvalid, hflat, hsz, hmax2⟩ := ih hmax (hlabel hle)
      refine ⟨l :: nm, ?_, ?_, ?_, hmax2⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨List.length_pos_iff.mpr hle, by omega⟩
        · exact hvalid x hx
      · rw [List.map_cons, List.flatten_cons, hspan, hflat, DnsEngine.Interface.name_flat_cons]
        rfl
      · rw [hsz, hsize]
        simp only [Dns.Name.wireLength, List.foldr_cons]
        omega

/-- RFC 1035 3.1 and 4.1.4: what the cursor writes for a name field keeps
its meaning wherever it lands. The octets are a valid name `name` written
in line, and a receiver decodes them to `name` at every offset, whatever
octets come before and after and whatever earlier names the message
holds: no pointer in the output refers to the bytes the name was borrowed
from. -/
theorem run_relocates {bytes : Slice U8} {ch : dns_message.Chains}
    {c c2 : dns_message.Cursor} {sps : List Span} (hr : Run bytes ch c sps c2)
    (hs : c.size.val ≤ 255) (hd : c.done = false) :
    ∃ nm : Dns.Name, nm.Valid ∧ (sps.map (spanBytes bytes)).flatten = nm.flat ∧
      ∀ (before after : Dns.Bytes) (tbl : Dns.Table), ∃ tbl',
        Dns.decodeName (before ++ (sps.map (spanBytes bytes)).flatten ++ after) tbl
          (before ++ (sps.map (spanBytes bytes)).flatten ++ after).length before.length =
          .ok (nm, before.length + nm.flat.length, tbl') := by
  obtain ⟨nm, hvalid, hflat, hsz, hmax⟩ := run_flat hr hs hd
  have hwl : nm.wireLength ≤ 255 := by omega
  refine ⟨nm, ⟨hvalid, hwl⟩, hflat, fun before after tbl => ?_⟩
  rw [hflat]
  exact ⟨_, DnsEngine.Interface.decodeName_flat nm ⟨hvalid, hwl⟩ before after tbl⟩

/-! ## `name_size`, the walk `rdata_size`, `Name::emitter` and the parser
check use -/

theorem name_size_loop_failed {bytes : Slice U8} {ch : dns_message.Chains}
    (c : dns_message.Cursor) (e : dns_message.Error) :
    dns_message.name_size_loop bytes ch c (some e) = ok (c, some e) := by
  rw [dns_message.name_size_loop]
  simp

/-- When `name_size`'s loop ends without an error, the cursor ran over the
whole name field to its root. -/
theorem name_size_loop_run {bytes : Slice U8} {ch : dns_message.Chains} :
    ∀ (n : Nat) (c c2 : dns_message.Cursor), 255 - c.size.val < n → c.size.val ≤ 255 →
    dns_message.name_size_loop bytes ch c none = ok (c2, none) →
    ∃ sps, Run bytes ch c sps c2
  | 0, _, _, hn, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, c, c2, hn, hs, h => by
    rw [dns_message.name_size_loop] at h
    simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte] at h
    split at h
    · rename_i hd
      simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨[], .stop c hd⟩
    rename_i hd
    obtain ⟨⟨r, c1⟩, hnext, h⟩ := bind_ok_inv h
    cases r with
    | Err e =>
      simp only [name_size_loop_failed] at h
      have := Result.ok_injective h
      simp at this
    | Ok x =>
      rcases next_spec hs hnext with ⟨hd', _⟩ | ⟨_, sp, rfl, l, _, _, hsize, hmax, _, _⟩
      · simp [hd'] at hd
      obtain ⟨sps, hrun⟩ := name_size_loop_run n c1 c2 (by omega) hmax h
      exact ⟨sp :: sps, .step c sp c1 sps c2 hnext hrun⟩

/-- `name_size` succeeds only on a name field that the cursor writes as a
valid name in line; the size it gives is that name's length. `rdata_size`
and `Name::emitter` use it, and the emitter's writing pass walks the same
cursor. -/
theorem name_size_spec {bytes : Slice U8} {ch : dns_message.Chains} {start limit size e : Usize}
    (h : dns_message.name_size bytes ch start limit = ok (.Ok (size, e))) :
    ∃ c c2 sps, dns_message.Cursor.new start limit = ok c ∧ Run bytes ch c sps c2 ∧
      ∃ nm : Dns.Name, nm.Valid ∧ (sps.map (spanBytes bytes)).flatten = nm.flat ∧
        size.val = nm.wireLength := by
  unfold dns_message.name_size at h
  obtain ⟨c, hc, h⟩ := bind_ok_inv h
  obtain ⟨⟨c2, failed⟩, hloop, h⟩ := bind_ok_inv h
  cases failed with
  | some err =>
    have := Result.ok_injective h
    cases this
  | none =>
    have h' := Result.ok_injective h
    simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at h'
    obtain ⟨rfl, -⟩ := h'
    have hnew : c.size.val = 0 ∧ c.done = false := by
      have hc' := Result.ok_injective hc
      subst hc'
      exact ⟨rfl, rfl⟩
    obtain ⟨sps, hrun⟩ := name_size_loop_run 256 c c2 (by omega) (by omega) hloop
    obtain ⟨nm, hvalid, hflat, hsz, hmax⟩ := run_flat hrun (by omega) hnew.2
    exact ⟨c, c2, sps, hc, hrun, nm, ⟨hvalid, by omega⟩, hflat, by omega⟩

/-! ## `Pieces::name` -/

/-- Where a cursor step leaves the cursor: just after the span it gave
(`Cursor::literal` moves `at` to the span's end). -/
theorem literal_at {c c' : dns_message.Cursor} {bytes : Slice U8} {sp : Span}
    (h : dns_message.Cursor.literal c bytes = ok (.Ok (some sp), c')) :
    sp.start = c.at ∧ c'.at = sp.end := by
  simp only [dns_message.Cursor.literal] at h
  repeat (first
    | (obtain ⟨_, _, h⟩ := bind_ok_inv h)
    | (split at h)
    | (simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq,
        Option.some.injEq] at h
       obtain ⟨rfl, rfl⟩ := h
       exact ⟨rfl, rfl⟩)
    | (have hh := Result.ok_injective h; simp at hh))

/-- After a step the cursor sits just after the span the step gave. -/
theorem next_at {c c' : dns_message.Cursor} {bytes : Slice U8} {ch : dns_message.Chains}
    {sp : Span} (h : dns_message.Cursor.next c bytes ch = ok (.Ok (some sp), c')) :
    c'.at = sp.end := by
  cases hd : c.done
  case true => rw [next_done hd] at h; simp at h
  rw [next_jump hd] at h
  obtain ⟨⟨r, c1⟩, -, h⟩ := bind_ok_inv h
  obtain ⟨cf, hb, h⟩ := bind_ok_inv h
  cases r with
  | Err e =>
    rw [Library.result_branch_err] at hb
    obtain rfl := Result.ok_injective hb
    obtain ⟨r1, hr1, h⟩ := bind_ok_inv h
    rw [Library.result_residual_same] at hr1
    obtain rfl := Result.ok_injective hr1
    simp at h
  | Ok u =>
    rw [Library.result_branch_ok] at hb
    obtain rfl := Result.ok_injective hb
    exact (literal_at h).2

/-- With no pointer at `at`, a step's span starts there: it is the label in
line at the cursor. -/
theorem next_inline {c c' : dns_message.Cursor} {bytes : Slice U8} {ch : dns_message.Chains}
    {sp : Span} (hp : dns_message.pointer bytes c.at = ok none)
    (h : dns_message.Cursor.next c bytes ch = ok (.Ok (some sp), c')) :
    sp.start = c.at := by
  cases hd : c.done
  case true => rw [next_done hd] at h; simp at h
  rw [next_jump hd] at h
  obtain ⟨⟨r, c1⟩, hj, h⟩ := bind_ok_inv h
  rw [jump_none hp] at hj
  have hj' := Result.ok_injective hj
  simp only [Prod.mk.injEq] at hj'
  obtain ⟨rfl, rfl⟩ := hj'
  obtain ⟨cf, hb, h⟩ := bind_ok_inv h
  rw [Library.result_branch_ok] at hb
  obtain rfl := Result.ok_injective hb
  exact (literal_at h).1

/-- A span ending where the next begins: their octets together. -/
theorem spanBytes_append (bytes : Slice U8) (a b e : Usize) (hab : a.val ≤ b.val)
    (hbe : b.val ≤ e.val) :
    spanBytes bytes { start := a, «end» := e } =
      spanBytes bytes { start := a, «end» := b } ++ spanBytes bytes { start := b, «end» := e } := by
  simp only [spanBytes]
  rw [← List.map_append]
  congr 1
  rw [show e.val - a.val = (b.val - a.val) + (e.val - b.val) by omega, List.take_add,
    List.drop_drop, show a.val + (b.val - a.val) = b.val by omega]

/-- A step's span holds at least its length octet, so it ends after it
starts. -/
theorem next_span_le {c c' : dns_message.Cursor} {bytes : Slice U8} {ch : dns_message.Chains}
    {sp : Span} (hs : c.size.val ≤ 255)
    (h : dns_message.Cursor.next c bytes ch = ok (.Ok (some sp), c')) :
    sp.start.val < sp.end.val ∧ c.size.val < c'.size.val ∧ c'.size.val ≤ 255 := by
  rcases next_spec hs h with ⟨-, hx, -⟩ | ⟨-, sp', hsp, l, -, hspan, hsize, hmax, -, -⟩
  · cases hx
  · cases hsp
    refine ⟨?_, by omega, hmax⟩
    by_contra hle
    have h0 : sp.end.val - sp.start.val = 0 := by omega
    simp only [spanBytes, h0, List.take_zero, List.map_nil] at hspan
    cases hspan

/-- Cursor steps one after another, each giving a span. -/
inductive Steps (bytes : Slice U8) (ch : dns_message.Chains) :
    dns_message.Cursor → List Span → dns_message.Cursor → Prop
  | nil (c : dns_message.Cursor) : Steps bytes ch c [] c
  | cons (c : dns_message.Cursor) (sp : Span) (c1 : dns_message.Cursor) (sps : List Span)
      (c2 : dns_message.Cursor) :
      dns_message.Cursor.next c bytes ch = ok (.Ok (some sp), c1) →
      Steps bytes ch c1 sps c2 → Steps bytes ch c (sp :: sps) c2

/-- The loop of `Pieces::name`: from a cursor just after the span
`[i, e)`, it takes the cursor's steps while the next octet is not a
pointer and the root has not been given. The span it gives runs from `i`
to the end of the last step's span, and its octets are those of `[i, e)`
and then those of each step in turn. -/
theorem name_loop_spec {bytes : Slice U8} {ch : dns_message.Chains} :
    ∀ (n : Nat) (c c' : dns_message.Cursor) (i e : Usize) (x : Option dns_message.Piece),
      255 - c.size.val < n → c.size.val ≤ 255 → c.at = e → i.val ≤ e.val →
      dns_message.Pieces.name_loop c bytes ch i e = ok (.Ok x, c') →
      ∃ e' sps, x = some (.Bytes { start := i, «end» := e' }) ∧ Steps bytes ch c sps c' ∧
        spanBytes bytes { start := i, «end» := e' } =
          spanBytes bytes { start := i, «end» := e } ++ (sps.map (spanBytes bytes)).flatten
  | 0, _, _, _, _, _, hn, _, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, c, c', i, e, x, hn, hs, hat, hie, h => by
    rw [dns_message.Pieces.name_loop] at h
    split at h
    · simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨e, [], rfl, .nil c, by simp⟩
    obtain ⟨o, hp, h⟩ := bind_ok_inv h
    dsimp only at h
    split at h
    · rename_i hnone
      have ho : o = none := by
        cases o with
        | none => rfl
        | some t => simp [core.option.Option.is_none] at hnone
      subst ho
      obtain ⟨⟨r, c1⟩, hnext, h⟩ := bind_ok_inv h
      obtain ⟨cf, hb, h⟩ := bind_ok_inv h
      cases r with
      | Err err =>
        rw [Library.result_branch_err] at hb
        obtain rfl := Result.ok_injective hb
        obtain ⟨r1, hr1, h⟩ := bind_ok_inv h
        rw [Library.result_residual_same] at hr1
        obtain rfl := Result.ok_injective hr1
        simp at h
      | Ok val =>
        rw [Library.result_branch_ok] at hb
        obtain rfl := Result.ok_injective hb
        cases val with
        | none => simp at h
        | some sp =>
          simp only at h
          have hstart : sp.start = c.at := next_inline hp hnext
          have hend : c1.at = sp.end := next_at hnext
          obtain ⟨hlt, hgrow, hmax⟩ := next_span_le hs hnext
          obtain ⟨e', sps, hx, hsteps, hbytes⟩ :=
            name_loop_spec n c1 c' i sp.end x (by omega) hmax hend
              (by rw [hstart, hat] at hlt; omega) h
          refine ⟨e', sp :: sps, hx, .cons c sp c1 sps c' hnext hsteps, ?_⟩
          rw [hbytes, spanBytes_append bytes i e sp.end hie
            (by rw [hstart, hat] at hlt; omega)]
          have hsp : sp = { start := e, «end» := sp.end } := by
            cases sp
            simp only at hstart ⊢
            rw [hstart, hat]
          rw [List.map_cons, List.flatten_cons, ← List.append_assoc, ← hsp]
    · simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨e, [], rfl, .nil c, by simp⟩

/-- The message writer's name step (`Pieces::name`, used for owners,
question names and every name inside RDATA). Past the root it gives no
piece and moves to the next part. Otherwise its piece is one span whose
octets are those of one or more cursor steps in turn: the labels in line
up to the next pointer go out together, so the pieces of a name field are
the spans of its `Run`, joined. -/
theorem pieces_name_spec {p p' : dns_message.Pieces} {bytes : Slice U8}
    {ch : dns_message.Chains} {next : dns_message.Part} {x : Option dns_message.Piece}
    (hs : p.cursor.size.val ≤ 255)
    (h : dns_message.Pieces.name p bytes ch next = ok (.Ok x, p')) :
    p'.part = (if x.isSome then p.part else next) ∧
    ((x = none ∧ dns_message.Cursor.next p.cursor bytes ch = ok (.Ok none, p'.cursor)) ∨
      ∃ sp sps, x = some (dns_message.Piece.Bytes sp) ∧ sps ≠ [] ∧
        Steps bytes ch p.cursor sps p'.cursor ∧
        spanBytes bytes sp = (sps.map (spanBytes bytes)).flatten) := by
  unfold dns_message.Pieces.name at h
  obtain ⟨⟨r, c⟩, hnext, h⟩ := bind_ok_inv h
  obtain ⟨cf, hb, h⟩ := bind_ok_inv h
  cases r with
  | Err e =>
    rw [Library.result_branch_err] at hb
    obtain rfl := Result.ok_injective hb
    obtain ⟨r1, hr1, h⟩ := bind_ok_inv h
    rw [Library.result_residual_same] at hr1
    obtain rfl := Result.ok_injective hr1
    have := Result.ok_injective h
    simp at this
  | Ok y =>
    rw [Library.result_branch_ok] at hb
    obtain rfl := Result.ok_injective hb
    cases y with
    | none =>
      have h' := Result.ok_injective h
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      exact ⟨by simp, Or.inl ⟨rfl, hnext⟩⟩
    | some first =>
      simp only at h
      obtain ⟨⟨r1, c1⟩, hloop, h⟩ := bind_ok_inv h
      have h' := Result.ok_injective h
      simp only [Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      obtain ⟨hlt, -, hmax⟩ := next_span_le hs hnext
      obtain ⟨e', sps, hx, hsteps, hbytes⟩ :=
        name_loop_spec 256 c c1 first.start first.end x (by omega) hmax (next_at hnext)
          (by omega) hloop
      subst hx
      refine ⟨by simp, Or.inr ⟨_, first :: sps, rfl, by simp,
        .cons p.cursor first c sps c1 hnext hsteps, ?_⟩⟩
      rw [hbytes, List.map_cons, List.flatten_cons]

#print axioms literal_spec
#print axioms next_spec
#print axioms run_flat
#print axioms run_relocates
#print axioms name_size_spec
#print axioms literal_at
#print axioms next_at
#print axioms next_inline
#print axioms spanBytes_append
#print axioms name_loop_spec
#print axioms pieces_name_spec

end DnsNameEmit
