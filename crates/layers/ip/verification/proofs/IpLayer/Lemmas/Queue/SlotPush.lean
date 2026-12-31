import IpLayer.Lemmas.Queue.PhysicalMessage
import IpLayer.Lemmas.Host.NoRoutes
import IpLayer.Lemmas.Host.SendsFrom6
import IpLayer.Lemmas.Host.StaticRouteSelection
import IpLayer.Lemmas.WireMut
import IpLayer.Inv.Owes
import IpLayer.Inv.Limit
import IpLayer.Effect.Constants

/-! # The ICMP output ring (`icmp::Icmp`) and error rate limit (`icmp::Limit`)

This file: `slot_push`, `limit_take_ok`, and more. What leaves the ring is in `Front.lean` and `Pop.lean`. `Owes` is in `Inv/Owes.lean`, `LimitInv` in `Inv/Limit.lean`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerQueue

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-! ## The ICMP output ring -/

/-- `Icmp.next` returns `q.count` when full, else `(q.start + q.len) % q.count`. -/
theorem next_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (_hc : 0 < q.count.val) (hs : q.start.val < q.count.val) (hl : q.len.val ≤ q.count.val)
    (hadd : q.count.val + q.count.val ≤ Usize.max) :
    ∃ r, icmp.Icmp.next mem q = ok r ∧
      (q.len.val = q.count.val → r = q.count) ∧
      (q.len.val < q.count.val → r.val = (q.start.val + q.len.val) % q.count.val ∧ r.val < q.count.val) := by
  have hstep : icmp.Icmp.next mem q ⦃ r =>
      (q.len.val = q.count.val → r = q.count) ∧
      (q.len.val < q.count.val → r.val = (q.start.val + q.len.val) % q.count.val ∧ r.val < q.count.val) ⦄ := by
    unfold icmp.Icmp.next
    by_cases hfull : q.len >= q.count
    · have heq : q.len.val = q.count.val := by scalar_tac
      simp only [hfull, ↓reduceIte, WP.spec_ok]
      exact ⟨fun _ => trivial, fun hlt => by omega⟩
    · have hlt : q.len.val < q.count.val := by scalar_tac
      simp only [hfull, ↓reduceIte]
      step as ⟨a, ha⟩
      by_cases hwrap : a >= q.count
      · simp only [hwrap, ↓reduceIte]
        step as ⟨b, hb⟩
        refine ⟨fun h => by omega, fun _ => ?_⟩
        have hge : q.count.val ≤ q.start.val + q.len.val := by scalar_tac
        have hlt2 : q.start.val + q.len.val < q.count.val + q.count.val := by omega
        have hmod : (q.start.val + q.len.val) % q.count.val = q.start.val + q.len.val - q.count.val := by
          have := Nat.mod_eq_sub_mod hge
          rw [this, Nat.mod_eq_of_lt (by omega)]
        exact ⟨by omega, by omega⟩
      · simp only [hwrap, ↓reduceIte, WP.spec_ok]
        have hlt1 : q.start.val + q.len.val < q.count.val := by scalar_tac
        exact ⟨fun h => by omega, fun _ => ⟨by rw [ha, Nat.mod_eq_of_lt hlt1], by omega⟩⟩
  exact ok_of_spec hstep

/-- When the ring is full, `Icmp.slot` returns `none` and changes nothing. -/
theorem slot_full
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (fs : List StackBoundary.Frame)
    (h : Owes mem q fs) (hadd : q.count.val + q.count.val ≤ Usize.max)
    (hfull : q.len.val = q.count.val) :
    ∃ back, icmp.Icmp.slot mem q = ok (none, back) ∧ ∀ o, back o = q := by
  obtain ⟨r, hr, hrf, _⟩ := next_spec mem q h.count_pos h.start_lt h.len_le hadd
  have hrc := hrf hfull
  unfold icmp.Icmp.slot
  refine ⟨fun _ => q, ?_, fun _ => rfl⟩
  simp [hr, hrc]

/-- What `Icmp.push` gives after the slot `s'` is written back: the ring `q'` owes `fs` and the
new frame, with the same `count` and `size`. -/
structure SlotPushed
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (fs : List StackBoundary.Frame)
    (back : Option (Slice U8) → icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (s' : Slice U8)
    (n : Usize) (hop : fictionet_core.addresses.Address) (q' : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  run : icmp.Icmp.push mem (back (some s')) n hop = ok q'
  owes : Owes mem q' (fs ++ [⟨addrOf hop, wire (s'.val.take n.val), 0⟩])
  count_eq : q'.count = q.count
  most_eq : q'.most = q.most
  size_eq : q'.size = q.size

/-- The message in a place just written: the first `n` octets of `s'`, to `hop`, in fragments of `piece` octets, or whole
when that is zero. -/
def written (s' : Slice U8) (n : Usize) (hop : fictionet_core.addresses.Address) (piece : Usize)
    (identification : U32) :
    OwedMessage :=
  { nextHop := addrOf hop, bytes := wire (s'.val.take n.val), tos := 0, piece := piece.val, gone := 0,
    identification := identification.val }

/-- What `Icmp.push_fragmented` gives after the slot `s'` is written back: the ring `q'` owes `fs` and the frames of
the new message, with the same `count` and `size`. -/
structure SlotPushedFragmented
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (fs : List StackBoundary.Frame)
    (back : Option (Slice U8) → icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (s' : Slice U8)
    (n : Usize) (hop : fictionet_core.addresses.Address) (piece : Usize) (identification : U32)
    (q' : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  run : icmp.Icmp.push_fragmented mem (back (some s')) n hop piece identification = ok q'
  owes : Owes mem q' (fs ++ (written s' n hop piece identification).frames)
  count_eq : q'.count = q.count
  most_eq : q'.most = q.most
  size_eq : q'.size = q.size

/-- Writing the slot `s'` back into the ring: it still owes `fs`, and `Icmp.push` appends the
new frame. -/
structure SlotWrittenBack
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (fs : List StackBoundary.Frame)
    (back : Option (Slice U8) → icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (s' : Slice U8) : Prop where
  owes : Owes mem (back (some s')) fs
  count_eq : (back (some s')).count = q.count
  most_eq : (back (some s')).most = q.most
  size_eq : (back (some s')).size = q.size
  start_eq : (back (some s')).start = q.start
  len_eq : (back (some s')).len = q.len
  push_fragmented : ∀ (n : Usize) (hop : fictionet_core.addresses.Address) (piece : Usize) (identification : U32),
          n.val ≤ q.size.val → (written s' n hop piece identification).Sound →
          ∃ q', SlotPushedFragmented mem q fs back s' n hop piece identification q'

/-- A message pushed to go whole is one frame. -/
theorem SlotWrittenBack.push {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {fs : List StackBoundary.Frame}
    {back : Option (Slice U8) → icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {s' : Slice U8}
    (post : SlotWrittenBack mem q fs back s') (n : Usize) (hop : fictionet_core.addresses.Address)
    (fits : n.val ≤ q.size.val)
    (ends : Whole.endsMessage ⟨addrOf hop, wire (s'.val.take n.val), 0⟩ = true)
    (own : IpLayerTop.HostMessage (wire (s'.val.take n.val))) :
    ∃ q', SlotPushed mem q fs back s' n hop q' := by
  obtain ⟨q', pushed⟩ := post.push_fragmented n hop 0#usize 0#u32 fits
    ⟨⟨ends, rfl⟩, rfl, own⟩
  have owes := pushed.owes
  rw [OwedMessage.frames_whole rfl] at owes
  exact ⟨q', pushed.run, owes, pushed.count_eq, pushed.most_eq, pushed.size_eq⟩

/-- What `Icmp.slot` hands out when the ring has room: the slot `sl` and its
write-back `back`; writing back keeps what the ring owes, and `Icmp.push` then appends the
new frame. -/
structure SlotPushPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (fs : List StackBoundary.Frame)
    (sl : Slice U8) (back : Option (Slice U8) → icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  run : icmp.Icmp.slot mem q = ok (some sl, back)
  slot_length : sl.length = q.size.val
  write_back : ∀ (s' : Slice U8), s'.length = q.size.val → SlotWrittenBack mem q fs back s'

/-- When the ring has room (`q.len < q.count`), `Icmp.slot` hands out a mutable
`q.size`-octet slice, writing back into the ring and calling `Icmp.push` appends
the new frame to `Owes`. -/
theorem slot_push
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ml : MemLaws mem)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (fs : List StackBoundary.Frame)
    (h : Owes mem q fs) (hadd : q.count.val + q.count.val ≤ Usize.max)
    (hroom : q.len.val < q.count.val) :
    ∃ (sl : Slice U8) (back : Option (Slice U8) → icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6),
      SlotPushPost mem q fs sl back := by
  obtain ⟨held, h, rfl⟩ := h
  have hc := h.count_pos; have hs := h.start_lt; have hl := h.len_le
  have hcs := h.arena_bound; have hsz_hi := h.size_le; have hlen := h.held_len
  obtain ⟨ms, bs, hsl⟩ := h.slices
  have hms := hsl.queue_ref; have hbs := hsl.bytes_ref; have hmsl := hsl.message_room
  have hbsl := hsl.byte_room; have hslot := hsl.slots
  obtain ⟨at', hat', _, hat_room⟩ := next_spec mem q hc hs hl hadd
  obtain ⟨hatv, hatlt⟩ := hat_room hroom
  have hat_ne : at' ≠ q.count := fun e => by
    have : at'.val = q.count.val := congrArg UScalar.val e
    omega
  have hmul_le : (at'.val + 1) * q.size.val ≤ q.count.val * q.size.val :=
    Nat.mul_le_mul_right _ (by omega)
  have hfrom_bound : at'.val * q.size.val + q.size.val ≤ bs.length := by
    rw [Nat.add_mul, Nat.one_mul] at hmul_le; omega
  have hmul_max : at'.val * q.size.val ≤ Usize.max := by
    have : at'.val * q.size.val ≤ q.count.val * q.size.val := Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨fr, hfr, hfrv⟩ := ok_of_spec (UScalar.mul_spec (x := at') (y := q.size) (by scalar_tac))
  obtain ⟨backB, hmutB, hrefB⟩ := ml.mutB q.bytes bs hbs
  obtain ⟨en, hen, henv⟩ := ok_of_spec (UScalar.add_spec (x := fr) (y := q.size) (by scalar_tac))
  obtain ⟨sl, idxBack, hidxMut, hidx⟩ :=
    range_index_mut_ok bs { start := fr, «end» := en } (by scalar_tac) (by scalar_tac)
  have hslv := hidx.val_eq; have hsll := hidx.length_eq
  have hidxBack := hidx.back_eq
  simp only [] at hsll
  have hsl_len : sl.length = q.size.val := by omega
  let slotBack : Option (Slice U8) → icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 := fun o =>
    let s2 := match o with | some s3 => s3 | none => sl
    { q with bytes := backB (idxBack s2) }
  have hslot_ok : icmp.Icmp.slot mem q = ok (some sl, slotBack) := by
    unfold icmp.Icmp.slot
    simp only [hat', bind_ok, hat_ne, ↓reduceIte, hfr, hmutB, hen,
      Slice.index_mut_SliceIndexRangeUsizeSliceInst]
    change (do
      let (s1, index_mut_back) ←
        core.slice.index.SliceIndexRangeUsizeSlice.index_mut { start := fr, «end» := en } bs
      ok (some s1, fun o =>
        { q with bytes := backB (index_mut_back (match o with | some s3 => s3 | _ => s1)) })) =
      ok (some sl, slotBack)
    rw [hidxMut]; simp only [bind_ok]
    change ok (some sl, fun o =>
        { q with bytes := backB (idxBack (match o with | some s3 => s3 | _ => sl)) }) =
      ok (some sl, slotBack)
    congr 2
    funext o; cases o <;> rfl
  refine ⟨sl, slotBack, { run := hslot_ok, slot_length := hsl_len, write_back := ?_ }⟩
  intro s' hs'len
  let bs' := idxBack s'
  have hbs'_val : bs'.val = bs.val.setSlice! fr.val s'.val := by
    dsimp only [bs']; rw [hidxBack s']
  have hbs'_len : bs'.length = bs.length := by
    simp only [Slice.length] at hbs'_val ⊢
    rw [hbs'_val, List.length_setSlice!]
  have hbs'_vlen : bs'.val.length = bs.val.length := hbs'_len
  have hs'_vlen : s'.val.length = q.size.val := hs'len
  have hfit_bs : fr.val + s'.val.length ≤ bs.val.length := by
    simp only [Slice.length] at hfrom_bound; omega
  have hbs'_eq : bs'.val = bs.val.take fr.val ++ s'.val ++ bs.val.drop (fr.val + s'.val.length) := by
    rw [hbs'_val, List.setSlice!, Nat.min_eq_left (by omega), List.take_length]
  have hlt1 : (bs.val.take fr.val).length = fr.val := by simp; omega
  have hlt2 : (bs.val.take fr.val ++ s'.val).length = fr.val + s'.val.length := by simp [hlt1]
  have hbs'_ref : mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref (backB bs') = ok bs' :=
    hrefB bs' hbs'_len
  have hss_out : ∀ (p : Nat) (hp : p < bs'.val.length),
      ¬ (fr.val ≤ p ∧ p < fr.val + s'.val.length) →
      bs'.val[p]'hp = bs.val[p]'(by omega) := by
    intro p hp hout
    by_cases h1 : p < fr.val
    · simp only [hbs'_eq]
      rw [List.getElem_append_left (by rw [hlt2]; omega),
        List.getElem_append_left (by rw [hlt1]; omega), List.getElem_take]
    · have h2 : fr.val + s'.val.length ≤ p := by omega
      simp only [hbs'_eq]
      rw [List.getElem_append_right (by rw [hlt2]; omega), List.getElem_drop]
      have hidx_eq : fr.val + s'.val.length + (p - (bs.val.take fr.val ++ s'.val).length) = p := by
        rw [hlt2]; omega
      simp only [hidx_eq]
  have hss_in : ∀ (p : Nat) (hp : p < bs'.val.length)
      (h1 : fr.val ≤ p) (h2 : p < fr.val + s'.val.length),
      bs'.val[p]'hp = s'.val[p - fr.val]'(by omega) := by
    intro p hp h1 h2
    simp only [hbs'_eq]
    rw [List.getElem_append_left (by rw [hlt2]; omega),
      List.getElem_append_right (by rw [hlt1]; omega)]
    simp only [hlt1]
  have hdisj : ∀ (k : Nat), k < q.count.val → k ≠ at'.val →
      (bs'.val.drop (k * q.size.val)).take q.size.val =
        (bs.val.drop (k * q.size.val)).take q.size.val := by
    intro k hk hne
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop]; simp only [Slice.length] at hbs'_len; rw [hbs'_len]
    · intro j hj1 hj2
      simp only [List.length_take, List.length_drop] at hj1
      have hj : j < q.size.val := by omega
      simp only [List.getElem_take, List.getElem_drop]
      have hpos_ne : ¬ (fr.val ≤ k * q.size.val + j ∧ k * q.size.val + j < fr.val + s'.val.length) := by
        rw [hfrv, show s'.val.length = q.size.val from hs'len]
        intro ⟨h1, h2⟩
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have : (k + 1) * q.size.val ≤ at'.val * q.size.val := Nat.mul_le_mul_right _ hlt
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        · have : (at'.val + 1) * q.size.val ≤ k * q.size.val := Nat.mul_le_mul_right _ hgt
          rw [Nat.add_mul, Nat.one_mul] at this; omega
      exact hss_out (k * q.size.val + j) (by omega) hpos_ne
  have htake_eq : ∀ (k len' : Nat), k < q.count.val → k ≠ at'.val → len' ≤ q.size.val →
      (bs'.val.drop (k * q.size.val)).take len' = (bs.val.drop (k * q.size.val)).take len' := by
    intro k len' hk hne hle
    have h1 := congrArg (List.take len') (hdisj k hk hne)
    simpa [List.take_take, Nat.min_eq_left hle] using h1
  have hslot_ne : ∀ (i : Nat), i < q.len.val → (q.start.val + i) % q.count.val ≠ at'.val := by
    intro i hi heq
    rw [hatv] at heq
    have hd1 := Nat.div_add_mod (q.start.val + i) q.count.val
    have hd2 := Nat.div_add_mod (q.start.val + q.len.val) q.count.val
    have hqle : (q.start.val + i) / q.count.val ≤ (q.start.val + q.len.val) / q.count.val :=
      Nat.div_le_div_right (by omega)
    have hmul : q.count.val * ((q.start.val + q.len.val) / q.count.val - (q.start.val + i) / q.count.val) =
        q.len.val - i := by
      rw [Nat.mul_sub]; omega
    by_cases hzd : (q.start.val + q.len.val) / q.count.val - (q.start.val + i) / q.count.val = 0
    · rw [hzd, Nat.mul_zero] at hmul; omega
    · have hge1 : 1 ≤ (q.start.val + q.len.val) / q.count.val - (q.start.val + i) / q.count.val := by omega
      have hgec := Nat.mul_le_mul_left q.count.val hge1
      rw [Nat.mul_one, hmul] at hgec
      omega
  have howes_back : Holds mem (slotBack (some s')) held := by
    refine { count_pos := hc, start_lt := hs, len_le := hl, arena_bound := hcs,
                             size_ge := h.size_ge, size_le := hsz_hi, held_len := hlen, sound := h.sound, begun := h.begun,
                             slices := ⟨ms, bs', { queue_ref := hms, bytes_ref := hbs'_ref, message_room := hmsl,
                                                   byte_room := by rw [hbs'_len]; exact hbsl, slots := ?_ }⟩ }
    intro i hi
    obtain ⟨m, hm, hml, hfi⟩ := hslot i hi
    refine ⟨m, hm, hml, ?_⟩
    rw [hfi]
    simp only [messageAt, frameAt, slotBack]
    rw [htake_eq _ m.len.val (Nat.mod_lt _ hc) (hslot_ne i (by omega)) hml]
  refine { owes := ⟨held, howes_back, rfl⟩, count_eq := rfl, most_eq := rfl, size_eq := rfl, start_eq := rfl, len_eq := rfl,
           push_fragmented := ?_ }
  intro n hop piece identification hn sound
  have hnext_back : icmp.Icmp.next mem (slotBack (some s')) = ok at' := by
    unfold icmp.Icmp.next at hat' ⊢
    exact hat'
  obtain ⟨backM, hmutM, hrefM⟩ := ml.mutM q.queue ms hms
  obtain ⟨ms', hupd, hms'eq⟩ := ok_of_spec
    (Slice.update_spec ms at' ({ len := n, hop, piece, gone := 0#usize, identification } : icmp.Message) (by omega))
  have hms'v : ms'.val =
      ms.val.set at'.val ({ len := n, hop, piece, gone := 0#usize, identification } : icmp.Message) := by
    rw [hms'eq]; simp [Slice.set, Slice.setAtNat]
  have hms'_len : ms'.length = ms.length := by
    simp only [Slice.length]; rw [hms'v, List.length_set]
  obtain ⟨l1, hl1, hl1v⟩ := ok_of_spec (UScalar.add_spec (x := q.len) (y := 1#usize) (by scalar_tac))
  have hl1v' : l1.val = q.len.val + 1 := hl1v
  have hms'_ref : mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref (backM ms') = ok ms' :=
    hrefM ms' hms'_len
  let q' : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 :=
    { slotBack (some s') with queue := backM ms', len := l1 }
  have hpush : icmp.Icmp.push_fragmented mem (slotBack (some s')) n hop piece identification = ok q' := by
    unfold icmp.Icmp.push_fragmented
    rw [hnext_back]; simp only [bind_ok]
    have hne' : ¬ at' = (slotBack (some s')).count := hat_ne
    simp only [hne', ↓reduceIte]
    show (do
      let (s, as_mut_back) ← mem.coreconvertAsMutSelf_MessagesSliceMessageInst.as_mut q.queue
      let s1 ← Slice.update s at' ({ len := n, hop, piece, gone := 0#usize, identification } : icmp.Message)
      let i ← q.len + 1#usize
      let t := as_mut_back s1
      ok { slotBack (some s') with queue := t, len := i }) = ok q'
    rw [hmutM]; simp only [bind_ok]
    change (do
      let s1 ← Slice.update ms at' ({ len := n, hop, piece, gone := 0#usize, identification } : icmp.Message)
      let i ← q.len + 1#usize
      ok { slotBack (some s') with queue := backM s1, len := i }) = ok q'
    rw [hupd]; simp only [bind_ok]
    rw [hl1]; simp only [bind_ok]
    rfl
  refine ⟨q', { run := hpush, owes := ⟨held ++ [written s' n hop piece identification], ?_, by simp⟩,
                 count_eq := rfl, most_eq := rfl, size_eq := rfl }⟩
  refine { count_pos := hc, start_lt := hs, len_le := by show l1.val ≤ q.count.val; omega,
                           arena_bound := hcs, size_ge := h.size_ge, size_le := hsz_hi,
                           held_len := by show (held ++ [_]).length = l1.val; simp [hlen, hl1v'],
                           sound := by simpa [or_imp, forall_and] using ⟨h.sound, sound⟩,
                           begun := by
                             have before := h.begun
                             cases held with
                             | nil => nofun
                             | cons => simpa [or_imp, forall_and, written] using before,
                           slices := ⟨ms', bs', { queue_ref := hms'_ref, bytes_ref := hbs'_ref,
                                                  message_room := by rw [hms'_len]; exact hmsl, byte_room := by rw [hbs'_len]; exact hbsl,
                                                  slots := ?_ }⟩ }
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hilt : i < held.length
  · obtain ⟨m, hm, hml, hfi⟩ := hslot i hilt
    have hne := hslot_ne i (by omega)
    refine ⟨m, ?_, hml, ?_⟩
    · show ms'.val[(q.start.val + i) % q.count.val]? = some m
      rw [hms'v, List.getElem?_set_ne (by omega)]
      exact hm
    · rw [List.getElem_append_left hilt, hfi]
      simp only [messageAt, frameAt, q', slotBack]
      rw [htake_eq _ m.len.val (Nat.mod_lt _ hc) hne hml]
  · have hieq : i = held.length := by omega
    subst hieq
    refine ⟨{ len := n, hop, piece, gone := 0#usize, identification }, ?_, hn, ?_⟩
    · show ms'.val[(q.start.val + held.length) % q.count.val]? = some _
      rw [hlen, ← hatv, hms'v, List.getElem?_set_self (by simp only [Slice.length] at hmsl; omega)]
    · rw [List.getElem_append_right (le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero, messageAt, frameAt, written, q', slotBack, hlen, ← hatv]
      congr 2
      apply congrArg
      apply List.ext_getElem
      · simp only [List.length_take, List.length_drop]
        simp only [Slice.length] at hbs'_len hfrom_bound
        rw [hbs'_len, show s'.val.length = q.size.val from hs'len]; omega
      · intro j hj1 hj2
        simp only [List.length_take] at hj1
        have hjn : j < n.val := by omega
        simp only [List.getElem_take, List.getElem_drop]
        rw [hss_in (at'.val * q.size.val + j) (by simp only [Slice.length] at hbs'_len hfrom_bound; omega)
          (by rw [hfrv]; omega) (by rw [hfrv, show s'.val.length = q.size.val from hs'len]; omega)]
        congr 1
        rw [hfrv]; omega

/-! ## `icmp::Limit` vs `Icmp6RateLimited 10 10` (RFC 4443 2.4 (f)) -/

theorem limitInv_new :
    icmp.Limit.new = ok { tokens := 10#u64, last := 0#u64 } ∧
      LimitInv { tokens := 10#u64, last := 0#u64 } [] := by
  have hB : icmp.BURST = 10#u64 := IpEffect.icmp_BURST_eq
  refine ⟨by unfold icmp.Limit.new; rw [hB],
    by refine { tokens_le := by decide, past_le_last := by simp, rate_limited := fun _ _ => by simp,
                potential := fun _ => by simp, tight := fun h => absurd h (by decide) }⟩

theorem limitInv_rateLimited (lim : icmp.Limit) (past : List Nat)
    (h : LimitInv lim past) : Icmp6RateLimited 9 1 (past.map (· / 100)) := h.rate_limited

/-- A token limit answers at any time: it takes one token at most, and allows the error when one was left. -/
theorem limit_take_spends (lim : icmp.Limit) (now : U64) (htok : lim.tokens.val ≤ 10) :
    ∃ allowed lim', icmp.Limit.take lim now = ok (allowed, lim') ∧ lim'.tokens.val ≤ 10 ∧
      lim.tokens.val ≤ lim'.tokens.val + 1 ∧ (0 < lim.tokens.val → allowed = true) := by
  have hB : icmp.BURST = 10#u64 := IpEffect.icmp_BURST_eq
  have htake : icmp.Limit.take lim now ⦃ res => res.2.tokens.val ≤ 10 ∧
      lim.tokens.val ≤ res.2.tokens.val + 1 ∧ (0 < lim.tokens.val → res.1 = true) ⦄ := by
    unfold icmp.Limit.take
    step as ⟨nt, hnt⟩
    step as ⟨lt, hlt⟩
    by_cases hgt : nt > lt
    · simp only [hgt, ↓reduceIte, hB]
      have hgtv : lt.val < nt.val := by scalar_tac
      step as ⟨el, hel⟩
      step as ⟨rm, hrm⟩
      by_cases hge : el >= rm
      · simp only [hge, ↓reduceIte, bind_ok]
        have hne0 : ¬ (10#u64 = 0#u64) := by decide
        simp only [hne0, ↓reduceIte]
        step as ⟨r, hr⟩
        exact ⟨by omega, by omega, fun _ => trivial⟩
      · simp only [hge, ↓reduceIte]
        have hlt_el : el.val < rm.val := by scalar_tac
        step as ⟨sum, hsum⟩
        by_cases hz : sum = 0#u64
        · have : sum.val = 0 := by rw [hz]; rfl
          omega
        · simp only [hz, ↓reduceIte]
          have hpos : 0 < sum.val := by
            have : sum.val ≠ 0 := fun e => hz (UScalar.eq_of_val_eq (by rw [e]; rfl))
            omega
          step as ⟨r, hr⟩
          exact ⟨by omega, by omega, fun _ => trivial⟩
    · simp only [hgt, ↓reduceIte]
      rw [bind_ok]
      change (if lim.tokens = 0#u64 then ok (false, ({ tokens := lim.tokens, last := lim.last } : icmp.Limit))
        else do
          let i2 ← lim.tokens - 1#u64
          ok (true, ({ tokens := i2, last := lim.last } : icmp.Limit))) ⦃ res => res.2.tokens.val ≤ 10 ∧
      lim.tokens.val ≤ res.2.tokens.val + 1 ∧ (0 < lim.tokens.val → res.1 = true) ⦄
      by_cases hz : lim.tokens = 0#u64
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hz), WP.spec_ok]
        exact ⟨htok, Nat.le_succ _, fun some_ => absurd (congrArg UScalar.val hz) (Nat.pos_iff_ne_zero.mp some_)⟩
      · simp only [hz, ↓reduceIte]
        have hpos : 0 < lim.tokens.val := by
          have : lim.tokens.val ≠ 0 := fun e => hz (UScalar.eq_of_val_eq (by rw [e]; rfl))
          omega
        step as ⟨r, hr⟩
        exact ⟨by omega, by omega, fun _ => trivial⟩
  obtain ⟨⟨b, l'⟩, hok, hle⟩ := ok_of_spec htake
  exact ⟨b, l', hok, hle⟩

/-- `icmp.Limit.take` always succeeds (`ok (allowed, lim')`) for any token count
`≤ 10` (used for the separate IPv4 error rate limit `host.limit4`). -/
theorem limit_take_ok (lim : icmp.Limit) (now : U64) (htok : lim.tokens.val ≤ 10) :
    ∃ allowed lim', icmp.Limit.take lim now = ok (allowed, lim') ∧ lim'.tokens.val ≤ 10 :=
  have ⟨allowed, lim', run, tokens, _⟩ := limit_take_spends lim now htok
  ⟨allowed, lim', run, tokens⟩

end IpLayerQueue
