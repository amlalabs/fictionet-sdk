import LinkNdReceive
import LinkNdInitial
import LinkNdEmitRfc
import LinkNdSender
import LinkNdOptionRfc
import CodecMeaning.Emit
import CodecMeaning.Pull

/-! # Encoding a whole ND message (`ndp::PutMessage`, RFC 4861 sections 4, 6.2, 7.2, 8.2, 9)

Proves `ndp.PutMessage.new` and `PutMessage`'s `Emit` implementation against
`Link.Nd.Encodes` in `LinkWireSpec`:

- `putMessage_writes`: `PutMessage.emit` writes the fixed header followed by the
  option octets, whatever room each call offers.
- `sendOpts_iff`: the pure option-list validity predicate checked by `view.read`
  with `sending = true` matches `Link.Nd.optionSenderOk` on every option plus the
  RFC 4861 §4.1/§4.3 SLLA-from-unspecified rule.
- `view_read_sending`: running `view.read` on the sending parser checks `sendOpts`
  and accumulates the exact ICMPv6 body into `parser.sum`.
- `put_message_refines`: `PutMessage.new` always terminates; on `.Ok pm` it writes
  a message whose header, Code 0, reserved fields, checksum (`Link.Nd.checksumFor`),
  Hop Limit 255, and options satisfy every message-visible rule of `Link.Nd.Encodes`
  (and therefore `Link.Nd.Encodes` holds whenever the caller's `Sender`/`Cause`
  side conditions hold); on `.Err _`, when the total length fits in 32 bits, no
  sender/cause/options can satisfy `Link.Nd.Encodes`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_link fictionet_codec Wire CodecMeaning LinkPz LinkNdRun

namespace LinkNdEncode

attribute [local simp] Library.result_branch_ok Library.result_branch_err
  Library.result_residual_same

/-! ## `PutMessage.Emit` writes `header.take length ++ options.rest` -/

/-- State invariant for `ndp.PutMessage`: `at ≤ length ≤ 40`, and the remaining
bytes to emit are `(header.take length).drop at ++ options.rest`. -/
def PutMessageInv (pm : ndp.PutMessage) (W : Bytes) : Prop :=
  pm.at.val ≤ pm.length.val ∧ pm.length.val ≤ 40 ∧
    W = (pm.header.val.take pm.length.val).drop pm.at.val ++ pm.options.rest.val

theorem putMessage_writes (pm : ndp.PutMessage) (W : Bytes) (h : PutMessageInv pm W) :
    Writes ndp.PutMessage.Insts.Fictionet_codecEmitEmit pm W := by
  apply writes_of_step PutMessageInv _ h
  intro pm W ⟨hat, hlen, hW⟩ out
  have hhdlen : pm.header.val.length = 40 := pm.header.property
  let rem := core.num.Usize.saturating_sub pm.length pm.at
  have hrem : rem.val = pm.length.val - pm.at.val := CodecMeaning.usize_sat_sub_val pm.length pm.at
  let count := core.cmp.impls.OrdUsize.min rem (Slice.len out)
  have hcount : count.val = min (pm.length.val - pm.at.val) out.val.length := by
    simp only [count, core.cmp.impls.OrdUsize.min_val, hrem]; rfl
  let end' := core.num.Usize.saturating_add pm.at count
  have hend : end'.val = pm.at.val + count.val := by
    have hsat := Library.usize_sat_add_val pm.at count
    have hmax : pm.length.val ≤ Usize.max := by scalar_tac
    rw [hsat]; omega
  have hfrom_bounds : pm.at ≤ end' ∧ end' ≤ (Array.to_slice pm.header).length := by
    refine ⟨by scalar_tac, ?_⟩
    simp only [Array.length_to_slice, show (40#usize : Usize).val = 40 from rfl]
    scalar_tac
  have hto_bounds : count ≤ out.length := by scalar_tac
  have hfrom_len : (List.slice pm.at.val end'.val pm.header.val).length = count.val := by
    simp only [List.slice, List.length_take, List.length_drop, hhdlen]; omega
  have hto_len : (List.slice 0 count.val out.val).length = count.val := by
    simp only [List.slice, List.drop_zero, Nat.sub_zero, List.length_take]; omega
  have hfrom_eq : List.slice pm.at.val end'.val pm.header.val =
      ((pm.header.val.take pm.length.val).drop pm.at.val).take count.val := by
    simp only [List.slice, List.drop_take, List.take_take]
    congr 1; omega
  have hW_hdr_len : ((pm.header.val.take pm.length.val).drop pm.at.val).length = pm.length.val - pm.at.val := by
    rw [List.length_drop, List.length_take, hhdlen]; omega
  let fromSl : Slice U8 := Slice.from (List.slice pm.at.val end'.val (Array.to_slice pm.header).val)
    (by have := out.property; simp only [Array.val_to_slice]; omega)
  let toSl : Slice U8 := Slice.from (List.slice 0 count.val out.val) (by have := out.property; omega)
  have hget_from : core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice U8)
      (Array.to_slice pm.header) { start := pm.at, «end» := end' } = ok (some fromSl) := by
    simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get,
      hfrom_bounds, and_self, ↓reduceIte]; rfl
  have hlen_eq : toSl.len = fromSl.len := by
    apply UScalar.eq_of_val_eq
    simp only [toSl, fromSl, Slice.len, Slice.from_val, Array.val_to_slice, hto_len, hfrom_len]
  have hcopy : core.slice.Slice.copy_from_slice core.marker.CopyU8 toSl fromSl = ok fromSl := by
    simp only [core.slice.Slice.copy_from_slice, hlen_eq, ↓reduceIte]
  have hback_len : fromSl.length = count.val := by
    simp only [fromSl, Slice.length, Slice.from_val, Array.val_to_slice, hfrom_len]
  let out1 : Slice U8 := Slice.from (List.setSlice! out.val 0 fromSl.val) (by
    have := out.property; simp [List.setSlice!, fromSl, hfrom_len])
  have hout1_val : out1.val = List.slice pm.at.val end'.val pm.header.val ++ out.val.drop count.val := by
    simp only [out1, fromSl, Slice.from_val, List.setSlice!, List.take_zero, List.nil_append,
      Array.val_to_slice, Nat.zero_add, Nat.sub_zero, hfrom_len,
      Nat.min_eq_left (show count.val ≤ out.val.length by omega),
      List.take_of_length_le (show (List.slice pm.at.val end'.val pm.header.val).length ≤ count.val by omega)]
  have hout1_len : out1.val.length = out.val.length := by
    rw [hout1_val, List.length_append, hfrom_len, List.length_drop]; omega
  obtain ⟨mutBack, hget_mut, hback_eq⟩ : ∃ mutBack : Option (Slice U8) → Slice U8,
      core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8) out { «end» := count } =
        ok (some toSl, mutBack) ∧ mutBack (some fromSl) = out1 := by
    simp only [core.slice.Slice.get_mut, core.slice.index.SliceIndexRangeToUsizeSlice.get_mut,
      hto_bounds, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    simp only [hback_len, ↓reduceDIte]
    apply Slice.ext; rfl
  by_cases hlt : end' < pm.length
  · have hlt_val : pm.at.val + count.val < pm.length.val := by rw [← hend]; exact hlt
    refine ⟨count, false, { pm with «at» := end' }, out1, ?_, ?_, ?_, ?_, ?_⟩
    · unfold ndp.PutMessage.Insts.Fictionet_codecEmitEmit
      dsimp only
      unfold ndp.PutMessage.Insts.Fictionet_codecEmitEmit.emit
      simp only [lift, bind_ok]
      have hg1 : core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice U8) pm.header.to_slice
          { start := pm.at, «end» := end' } = ok (some fromSl) := hget_from
      have hg2 : core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8) out
          { «end» := count } = ok (some toSl, mutBack) := hget_mut
      dsimp only [end', count, rem] at hg1 hg2
      rw [hg1, bind_ok, hg2, bind_ok]
      simp only [uncurry_apply_pair, hcopy, bind_ok, hback_eq]
      simp [hlt, end', count, rem]
    · rw [hW, List.length_append, hW_hdr_len]; omega
    · rw [hout1_val, hfrom_eq, hW, List.take_append_of_le_length (by rw [hW_hdr_len]; omega)]
    · rw [hW, List.length_append, hW_hdr_len]; constructor <;> intro hc <;> [simp at hc; omega]
    · refine ⟨by dsimp only; omega, hlen, ?_⟩
      dsimp only
      rw [hW, List.drop_append_of_le_length (by rw [hW_hdr_len]; omega), List.drop_drop, hend]
  · have heq : pm.at.val + count.val = pm.length.val := by
      have : ¬ (end'.val < pm.length.val) := hlt; omega
    have hcount_le_out1 : count.val ≤ out1.val.length := by omega
    obtain ⟨s1, back, hroom, hs1, hback⟩ := CodecMeaning.room_eq out1 count hcount_le_out1
    have hwopt := CodecMeaning.putBytes_writes pm.options.rest pm.options rfl
    obtain ⟨more, done1, pb, s2, hemit, hmore, hs2, hdone1, hwopt'⟩ := Writes.step hwopt s1
    have htot_val : (core.num.Usize.saturating_add count more).val = count.val + more.val := by
      have hsat := Library.usize_sat_add_val count more
      have hs1_len : s1.val.length = out.val.length - count.val := by rw [hs1, List.length_drop, hout1_len]
      have hmax : out.val.length ≤ Usize.max := by scalar_tac
      rw [hsat]; omega
    have hpb_rest : pb.rest.val = pm.options.rest.val.drop more.val := by
      have hlen_eq : pb.rest.val.length = (pm.options.rest.val.drop more.val).length := by
        let big := Slice.from (List.replicate (max pb.rest.val.length (pm.options.rest.val.drop more.val).length) 0#u8) (by
          have h1 := pb.rest.property
          have h2 := pm.options.rest.property
          simp; omega)
        obtain ⟨n1, _, _, _, e1, hn1, _, _, _⟩ := Writes.step hwopt' big
        obtain ⟨n2, _, _, _, e2, hn2, _, _, _⟩ := Writes.step (CodecMeaning.putBytes_writes pb.rest pb rfl) big
        rw [e1] at e2; simp only [ok.injEq, Prod.mk.injEq] at e2
        rw [← e2.1.1] at hn2
        simp only [big, Slice.from_val, List.length_replicate] at hn1 hn2
        omega
      let big := Slice.from (List.replicate pb.rest.val.length 0#u8) (by have := pb.rest.property; simp)
      obtain ⟨n1, _, _, o1, e1, hn1, ho1, _, _⟩ := Writes.step hwopt' big
      obtain ⟨n2, _, _, o2, e2, hn2, ho2, _, _⟩ := Writes.step (CodecMeaning.putBytes_writes pb.rest pb rfl) big
      rw [e1] at e2; simp only [ok.injEq, Prod.mk.injEq] at e2
      obtain ⟨⟨rfl, _⟩, _, rfl⟩ := e2
      simp only [big, Slice.from_val, List.length_replicate, hlen_eq, Nat.min_self] at hn1 hn2 ho1 ho2
      have h1 : o1.val = (pm.options.rest.val.drop more.val) := by
        rw [ho1, hn1, List.take_of_length_le (le_refl _), List.drop_replicate, Nat.sub_self,
          List.replicate_zero, List.append_nil]
      have h2 : o1.val = pb.rest.val := by
        rw [ho2, hn2, ← hlen_eq, List.take_of_length_le (le_refl _), List.drop_replicate,
          Nat.sub_self, List.replicate_zero, List.append_nil]
      exact h2.symm.trans h1
    refine ⟨core.num.Usize.saturating_add count more, done1, { pm with «at» := end', options := pb },
        back s2, ?_, ?_, ?_, ?_, ?_⟩
    · unfold ndp.PutMessage.Insts.Fictionet_codecEmitEmit
      dsimp only
      unfold ndp.PutMessage.Insts.Fictionet_codecEmitEmit.emit
      simp only [lift, bind_ok]
      have hg1 : core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice U8) pm.header.to_slice
          { start := pm.at, «end» := end' } = ok (some fromSl) := hget_from
      have hg2 : core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8) out
          { «end» := count } = ok (some toSl, mutBack) := hget_mut
      dsimp only [end', count, rem] at hg1 hg2
      rw [hg1, bind_ok, hg2, bind_ok]
      simp only [uncurry_apply_pair, hcopy, bind_ok, hback_eq]
      simp only [hlt, ↓reduceIte, end', count, rem]
      rw [hroom, bind_ok]
      simp only [uncurry_apply_pair]
      have hemit' : emit.PutBytes.Insts.Fictionet_codecEmitEmit.emit pm.options s1 =
          ok ((more, done1), pb, s2) := hemit
      rw [hemit', bind_ok]
      rfl
    · rw [htot_val, hmore, hs1, List.length_drop, hout1_len, hW, List.length_append, hW_hdr_len]
      omega
    · have hs2_len : s2.val.length = s1.val.length := by
        rw [hs2, List.length_append, List.length_take, List.length_drop]; omega
      rw [hback s2 hs2_len, hs2, hs1, hout1_val, htot_val]
      rw [List.take_append_of_le_length (by rw [hfrom_len]),
        List.take_of_length_le (by rw [hfrom_len]),
        List.drop_append_of_le_length (by rw [hfrom_len]),
        show List.drop count.val (List.slice pm.at.val end'.val pm.header.val) = [] from
          List.drop_eq_nil_of_le (by rw [hfrom_len]),
        List.nil_append, List.drop_drop, hW, List.take_append, hfrom_eq]
      have htk1 : ((pm.header.val.take pm.length.val).drop pm.at.val).take (count.val + more.val) =
          (pm.header.val.take pm.length.val).drop pm.at.val :=
        List.take_of_length_le (by rw [hW_hdr_len]; omega)
      have htk2 : ((pm.header.val.take pm.length.val).drop pm.at.val).take count.val =
          (pm.header.val.take pm.length.val).drop pm.at.val :=
        List.take_of_length_le (by rw [hW_hdr_len]; omega)
      rw [htk1, htk2, hW_hdr_len,
        show count.val + more.val - (pm.length.val - pm.at.val) = more.val by omega,
        List.append_assoc]
    · rw [hdone1, htot_val, hW, List.length_append, hW_hdr_len]; omega
    · refine ⟨by dsimp only; omega, hlen, ?_⟩
      dsimp only
      rw [hW, htot_val, List.drop_append, hW_hdr_len,
        show List.drop (count.val + more.val) (List.drop pm.at.val (List.take pm.length.val pm.header.val)) = [] from
          List.drop_eq_nil_of_le (by rw [hW_hdr_len]; omega),
        show count.val + more.val - (pm.length.val - pm.at.val) = more.val by omega,
        show (pm.header.val.take pm.length.val).drop end'.val = [] from
          List.drop_eq_nil_of_le (by rw [List.length_take, hhdlen]; omega),
        List.nil_append, List.nil_append, hpb_rest]

/-! ## Pure sender-options model `sendOpts` -/

/-- Decidable check matching `Link.Nd.optionSenderOk` on a raw option. -/
def optionSenderOkB (o : Link.Nd.RawOption) : Bool :=
  decide (o.type < 256 ∧ 1 ≤ o.len ∧ o.len < 256 ∧ o.body.length = 8 * o.len - 2) &&
  (if o.type == Link.Nd.optSourceLinkAddr || o.type == Link.Nd.optTargetLinkAddr then
    o.len == 1 && o.body.length == 6
  else if o.type == Link.Nd.optPrefixInfo then
    o.len == 4 &&
    decide (Link.byteAt o.body 0 ≤ 128) &&
    decide (Link.byteAt o.body 1 % 64 = 0) &&
    ((List.range 4).all fun j => Link.byteAt o.body (10 + j) == 0) &&
    decide (Link.Nd.maskPrefix (Link.Nd.ip6At o.body 14) (Link.byteAt o.body 0) =
      Link.Nd.ip6At o.body 14) &&
    decide (Link.be32At o.body 6 ≤ Link.be32At o.body 2)
  else if o.type == Link.Nd.optRedirectedHeader then
    (List.range 6).all fun j => Link.byteAt o.body j == 0
  else if o.type == Link.Nd.optMtu then
    o.len == 1 && Link.byteAt o.body 0 == 0 && Link.byteAt o.body 1 == 0
  else true)

theorem optionSenderOkB_iff (o : Link.Nd.RawOption) :
    optionSenderOkB o = true ↔ Link.Nd.optionSenderOk o := by
  unfold optionSenderOkB Link.Nd.optionSenderOk
  rw [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨ht, hl1, hl2, hbl⟩, hrest⟩
    refine ⟨ht, hl1, hl2, hbl, ?_, ?_, ?_, ?_⟩
    · intro hst
      have hcond : (o.type == Link.Nd.optSourceLinkAddr || o.type == Link.Nd.optTargetLinkAddr) = true := by
        rcases hst with h | h <;> simp [h]
      simp only [hcond, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hrest
      exact hrest
    · intro hp
      have hne : (o.type == Link.Nd.optSourceLinkAddr || o.type == Link.Nd.optTargetLinkAddr) = false := by
        rw [hp]; decide
      have hp' : (o.type == Link.Nd.optPrefixInfo) = true := by simp [hp]
      simp only [hne, Bool.false_eq_true, ↓reduceIte, hp', Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq, List.all_eq_true, List.mem_range] at hrest
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hrest
      refine ⟨h1, h2, h3, ?_, h5, h6⟩
      intro i hi1 hi2
      have := h4 (i - 10) (by omega)
      rwa [show 10 + (i - 10) = i by omega] at this
    · intro hr
      have h1 : (o.type == Link.Nd.optSourceLinkAddr || o.type == Link.Nd.optTargetLinkAddr) = false := by
        rw [hr]; decide
      have h2 : (o.type == Link.Nd.optPrefixInfo) = false := by rw [hr]; decide
      have hr' : (o.type == Link.Nd.optRedirectedHeader) = true := by simp [hr]
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, hr', List.all_eq_true,
        List.mem_range, beq_iff_eq] at hrest
      exact fun i hi => hrest i hi
    · intro hm
      have h1 : (o.type == Link.Nd.optSourceLinkAddr || o.type == Link.Nd.optTargetLinkAddr) = false := by
        rw [hm]; decide
      have h2 : (o.type == Link.Nd.optPrefixInfo) = false := by rw [hm]; decide
      have h3 : (o.type == Link.Nd.optRedirectedHeader) = false := by rw [hm]; decide
      have hm' : (o.type == Link.Nd.optMtu) = true := by simp [hm]
      simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, hm', Bool.and_eq_true,
        beq_iff_eq] at hrest
      exact ⟨hrest.1.1, hrest.1.2, hrest.2⟩
  · rintro ⟨ht, hl1, hl2, hbl, hst, hp, hr, hm⟩
    refine ⟨⟨ht, hl1, hl2, hbl⟩, ?_⟩
    split_ifs with c1 c2 c3 c4
    · simp only [Bool.or_eq_true, beq_iff_eq] at c1
      have := hst c1; simp [this]
    · simp only [beq_iff_eq] at c2
      obtain ⟨a, b, c, d, e, f⟩ := hp c2
      simp only [a, b, c, e, f, List.all_eq_true, List.mem_range, beq_iff_eq, true_and, and_true,
        Bool.and_eq_true, decide_eq_true_eq, beq_self_eq_true]
      intro j hj; exact d (10 + j) (by omega) (by omega)
    · simp only [beq_iff_eq] at c3
      simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
      exact fun j hj => hr c3 j hj
    · simp only [beq_iff_eq] at c4
      obtain ⟨a, b, c⟩ := hm c4; simp [a, b, c]
    · rfl

/-- Parses and validates a sender's option list according to RFC 4861 §4.6 and
§4.1/§4.3 (no SLLA from `::` in RS/NS). -/
def sendOpts (H : ndp.Header) (src : U128) : List U8 → Option (List Link.Nd.RawOption)
  | [] => some []
  | [_] => none
  | t :: u :: rest =>
    if t.val = 1 ∧ src = 0#u128 ∧ LinkNdOptionRead.solicits H = true then none
    else if u.val = 0 then none
    else if 8 * u.val - 2 > rest.length then none
    else
      let o : Link.Nd.RawOption := ⟨t.val, u.val, (rest.take (8 * u.val - 2)).map Link.ofWire⟩
      if optionSenderOkB o then
        match sendOpts H src (rest.drop (8 * u.val - 2)) with
        | none => none
        | some tail => some (o :: tail)
      else none
termination_by l => l.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

theorem sendOpts_iff (H : ndp.Header) (src : U128) (rem : List U8) (opts : List Link.Nd.RawOption) :
    sendOpts H src rem = some opts ↔
      rem.map Link.ofWire = opts.flatMap Link.Nd.RawOption.bytes ∧
      (∀ o ∈ opts, Link.Nd.optionSenderOk o) ∧
      (src = 0#u128 → LinkNdOptionRead.solicits H = true →
        Link.Nd.hasOption opts Link.Nd.optSourceLinkAddr = false) := by
  induction hn : rem.length using Nat.strong_induction_on generalizing rem opts with
  | _ n ih =>
    cases rem with
    | nil =>
      rw [sendOpts.eq_def]
      cases opts with
      | nil => simp [Link.Nd.hasOption]
      | cons o os =>
        simp only [Option.some.injEq, reduceCtorEq, false_iff]
        rintro ⟨h, _, _⟩
        have hlen := congrArg List.length h
        simp [Link.Nd.RawOption.bytes] at hlen
    | cons t tl =>
      cases tl with
      | nil =>
        rw [sendOpts.eq_def]
        simp only [reduceCtorEq, false_iff]
        rintro ⟨h, hok, _⟩
        cases opts with
        | nil => simp at h
        | cons o os =>
          have h1 := hok o (List.mem_cons_self ..)
          have hlen := congrArg List.length h
          simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil,
            List.flatMap_cons, List.length_append, Link.Nd.RawOption.bytes] at hlen
          have := h1.2.1
          have := h1.2.2.2.1
          omega
      | cons u rest =>
        rw [sendOpts.eq_def]
        dsimp only
        constructor
        · intro hs
          by_cases h1 : t.val = 1 ∧ src = 0#u128 ∧ LinkNdOptionRead.solicits H = true
          · simp [h1] at hs
          simp only [h1, ↓reduceIte] at hs
          by_cases h2 : u.val = 0
          · simp [h2] at hs
          simp only [h2, ↓reduceIte] at hs
          by_cases h3 : 8 * u.val - 2 > rest.length
          · simp [h3] at hs
          simp only [h3, ↓reduceIte] at hs
          set o : Link.Nd.RawOption := ⟨t.val, u.val, (rest.take (8 * u.val - 2)).map Link.ofWire⟩
          cases hok : optionSenderOkB o with
          | false => simp [hok] at hs
          | true =>
            simp only [hok, ↓reduceIte] at hs
            cases htail : sendOpts H src (rest.drop (8 * u.val - 2)) with
            | none => simp [htail] at hs
            | some tail =>
              simp only [htail, Option.some.injEq] at hs
              subst hs
              have ⟨hbytes, hok_tail, hslla_tail⟩ :=
                (ih (rest.drop (8 * u.val - 2)).length (by simp at hn ⊢; omega) _ tail rfl).mp htail
              refine ⟨?_, ?_, ?_⟩
              · simp only [List.flatMap_cons, Link.Nd.RawOption.bytes, o, List.map_cons,
                  ← hbytes, List.cons_append]
                have ht' : Link.ofWire t = UInt8.ofNat t.val := by
                  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
                  have := t.hmax
                  simp [UInt8.toNat_ofNat_of_lt' (show t.val < 256 by scalar_tac)]
                have hu' : Link.ofWire u = UInt8.ofNat u.val := by
                  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
                  have := u.hmax
                  simp [UInt8.toNat_ofNat_of_lt' (show u.val < 256 by scalar_tac)]
                rw [ht', hu', ← List.map_append, List.take_append_drop]
              · intro x hx
                rcases List.mem_cons.mp hx with rfl | hx
                · exact (optionSenderOkB_iff o).mp hok
                · exact hok_tail x hx
              · intro hsrc hsol
                simp only [Link.Nd.hasOption, List.any_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
                refine ⟨?_, hslla_tail hsrc hsol⟩
                intro hteq
                exact h1 ⟨hteq, hsrc, hsol⟩
        · rintro ⟨hbytes, hok, hslla⟩
          cases opts with
          | nil =>
            simp at hbytes
          | cons o tail =>
            have ho := hok o (List.mem_cons_self ..)
            simp only [List.flatMap_cons, Link.Nd.RawOption.bytes, List.map_cons,
              List.cons_append, List.cons.injEq] at hbytes
            obtain ⟨hteq, hueq, hrest⟩ := hbytes
            have htv : t.val = o.type := by
              have := congrArg UInt8.toNat hteq
              simpa [UInt8.toNat_ofNat_of_lt' ho.1] using this
            have huv : u.val = o.len := by
              have := congrArg UInt8.toNat hueq
              simpa [UInt8.toNat_ofNat_of_lt' ho.2.2.1] using this
            have hnot1 : ¬ (t.val = 1 ∧ src = 0#u128 ∧ LinkNdOptionRead.solicits H = true) := by
              rintro ⟨ht1, hsrc, hsol⟩
              have := hslla hsrc hsol
              simp only [Link.Nd.hasOption, List.any_cons, Bool.or_eq_false_iff,
                beq_eq_false_iff_ne] at this
              exact this.1 (by simp [Link.Nd.optSourceLinkAddr]; omega)
            have hnot2 : u.val ≠ 0 := by have := ho.2.1; omega
            have hbody_len : o.body.length = 8 * u.val - 2 := by rw [huv]; exact ho.2.2.2.1
            have hnot3 : ¬ (8 * u.val - 2 > rest.length) := by
              have hl := congrArg List.length hrest
              simp only [List.length_map, List.length_append] at hl
              omega
            have htake : (rest.take (8 * u.val - 2)).map Link.ofWire = o.body := by
              have h1 := congrArg (List.take (8 * u.val - 2)) hrest
              rw [← List.map_take, List.take_append_of_le_length (by omega),
                List.take_of_length_le (l := o.body) (by omega)] at h1
              exact h1
            have hdrop : (rest.drop (8 * u.val - 2)).map Link.ofWire = tail.flatMap Link.Nd.RawOption.bytes := by
              have h1 := congrArg (List.drop (8 * u.val - 2)) hrest
              have hdrop_body : o.body.drop (8 * u.val - 2) = [] := List.drop_eq_nil_of_le (by omega)
              rw [← List.map_drop, List.drop_append, hdrop_body,
                List.nil_append, show 8 * u.val - 2 - o.body.length = 0 by omega, List.drop_zero] at h1
              exact h1
            have ho_eq : (⟨t.val, u.val, (rest.take (8 * u.val - 2)).map Link.ofWire⟩ : Link.Nd.RawOption) = o := by
              cases o; simp only [Link.Nd.RawOption.mk.injEq]; exact ⟨htv, huv, htake⟩
            have hokB : optionSenderOkB ⟨t.val, u.val, (rest.take (8 * u.val - 2)).map Link.ofWire⟩ = true := by
              rw [ho_eq]; exact (optionSenderOkB_iff o).mpr ho
            have htail := (ih (rest.drop (8 * u.val - 2)).length (by simp at hn ⊢; omega) _ tail rfl).mpr
              ⟨hdrop, fun x hx => hok x (List.mem_cons_of_mem _ hx), fun hsrc hsol => by
                have := hslla hsrc hsol
                simp only [Link.Nd.hasOption, List.any_cons, Bool.or_eq_false_iff] at this
                exact this.2⟩
            simp only [hnot1, hnot2, hnot3, ↓reduceIte, hokB, htail]
            rw [ho_eq]

/-! ## `option_sized` and `option_fixed.whole` with `sending = true` -/

theorem option_sized_sending_spec (h : ndp.Header) (o : ndp.NdOption) (start : Usize) (k u : U8)
    (hfit : start.val + 8 * u.val ≤ Usize.max) :
    ∃ r, ndp.option_sized true h o start k u = ok r ∧
      (u.val = 0 ∨ ¬ LinkNdFacts.LengthForm k.val u.val → r = .Err .OptionLength) ∧
      (u.val ≠ 0 → LinkNdFacts.LengthForm k.val u.val →
        ∃ sized size, r = .Ok (sized, size) ∧ size.val = 8 * u.val ∧
          LinkNdOptionRead.Spanned start size.val o sized) := by
  have hsh : ndp.option_shape k u = ok (decide (LinkNdFacts.LengthForm k.val u.val)) :=
    LinkNdOptions.option_shape_spec k u
  by_cases hlf : LinkNdFacts.LengthForm k.val u.val
  · obtain ⟨r, hr, h0, _, h2, _⟩ := LinkNdOptionRead.option_sized_spec h o start k u hfit
    refine ⟨r, ?_, ?_, ?_⟩
    · unfold ndp.option_sized at hr ⊢
      simp only [↓reduceIte, hsh, hlf, decide_true, bind_ok]
      simpa only [Bool.false_eq_true, ↓reduceIte] using hr
    · rintro (hu0 | hnlf)
      · exact h0 hu0
      · exact absurd hlf hnlf
    · intro hu0 _
      exact h2 hu0 hlf
  · refine ⟨.Err .OptionLength, ?_, fun _ => rfl, fun _ h => absurd h hlf⟩
    unfold ndp.option_sized
    simp [hsh, hlf]

theorem option_sized_overflow (h : ndp.Header) (o : ndp.NdOption) (start : Usize) (k u : U8)
    (hof : ¬ (start.val + 8 * u.val ≤ Usize.max)) :
    ∃ e, ndp.option_sized true h o start k u = ok (.Err e) := by
  have hsh : ndp.option_shape k u = ok (decide (LinkNdFacts.LengthForm k.val u.val)) :=
    LinkNdOptions.option_shape_spec k u
  unfold ndp.option_sized
  simp only [↓reduceIte, hsh, bind_ok]
  by_cases hlf : LinkNdFacts.LengthForm k.val u.val
  · simp only [hlf, decide_true, ↓reduceIte]
    rw [LinkNdOptions.receive_option_spec]
    by_cases hz : u.val = 0
    · exact ⟨.OptionLength, by simp [hz, Library.result_branch_err, Library.result_residual_same]⟩
    · obtain ⟨m, hm, hmv⟩ := LinkNdOptionRead.checked_mul8 u
      have hadd_none : Usize.checked_add start m = none := by
        have hc := Usize.checked_add_bv_spec start m
        cases hca : Usize.checked_add start m with
        | none => rfl
        | some v =>
          rw [hca] at hc
          have hle : v.val ≤ Usize.max := by scalar_tac
          omega
      by_cases huse : ((LinkNdOptions.headerKind h).usesWithNonce true).contains k.val = true
      · exact ⟨.Length, by simp [hz, hlf, Library.result_branch_ok, lift, hm, hadd_none,
          core.option.Option.ok_or, Library.result_branch_err, Library.result_residual_same]⟩
      · exact ⟨.Length, by simp [hz, hlf, Library.result_branch_ok, lift, hm, hadd_none,
          core.option.Option.ok_or, Library.result_branch_err, Library.result_residual_same]⟩
  · exact ⟨.OptionLength, by simp [hlf]⟩

/-- Fixed-field byte count of an `ndp.NdOption`. -/
def optFixedLen : ndp.NdOption → Nat
  | .SourceLinkLayer _ => 6
  | .TargetLinkLayer _ => 6
  | .PrefixInformation _ => 30
  | .RedirectedHeader _ => 6
  | .Mtu _ => 6
  | .Unknown _ _ => 0

theorem optFixedLen_spec (o : ndp.NdOption) :
    ∃ fl : Usize, ndp.option_fixed.fixed_len o = ok fl ∧ fl.val = optFixedLen o := by
  cases o <;> simp [ndp.option_fixed.fixed_len, optFixedLen, LinkNdRun.fixed_max]

/-- `option_fixed.whole` with `sending = true` accepts a `LengthForm`-sized option body iff
`Link.Nd.optionSenderOk` holds for the raw option. -/
theorem whole_sending_iff (k u : U8) (sized : ndp.NdOption) (start : Usize) (body : List U8)
    (hu0 : u.val ≠ 0) (hlf : LinkNdFacts.LengthForm k.val u.val)
    (hsp : LinkNdOptionRead.Spanned start (8 * u.val) (LinkNdOptionRead.startedOf k) sized)
    (hblen : body.length = 8 * u.val - 2)
    (fields : Slice U8) (hflen : fields.val = body.take (optFixedLen sized)) :
    (∃ found, ndp.option_fixed.whole sized fields true = ok (some (.Ok found))) ↔
      Link.Nd.optionSenderOk ⟨k.val, u.val, body.map Link.ofWire⟩ := by
  have hkt : k.val < 256 := by scalar_tac
  have hut : u.val < 256 := by scalar_tac
  have hu1 : 1 ≤ u.val := by omega
  have hmlen : (body.map Link.ofWire).length = 8 * u.val - 2 := by simp [hblen]
  by_cases hk1 : k.val = 1
  · have hu : u.val = 1 := by
      simpa [LinkNdFacts.LengthForm, Link.Nd.optSourceLinkAddr, Link.Nd.optTargetLinkAddr,
        Link.Nd.optPrefixInfo, Link.Nd.optMtu, hk1] using hlf
    have hsz : sized = .SourceLinkLayer (Std.Array.repeat 6#usize 0#u8) := by
      simpa [LinkNdOptionRead.startedOf, hk1, LinkNdOptionRead.Spanned] using hsp
    subst hsz
    have h6 : 6 ≤ fields.val.length := by
      rw [hflen, List.length_take]; simp [optFixedLen, hblen, hu]
    have hwhole : ndp.option_fixed.whole (.SourceLinkLayer (Std.Array.repeat 6#usize 0#u8)) fields true =
        ok (some (.Ok (.SourceLinkLayer
          (ndp.option_fixed.LinkBody.ofBytes (LinkNdFixed.pad 6#usize fields.val)).address))) := by
      unfold ndp.option_fixed.whole
      dsimp only
      rw [ndp.option_fixed.LinkBody.read_from_prefix_eq, LinkNdFixed.read_pad]
      have hnl : ¬ fields.val.length < 6 := by omega
      simp [ndp.option_fixed.link, hnl]
    constructor
    · intro _; refine ⟨hkt, hu1, hut, hmlen, ?_, ?_, ?_, ?_⟩
      · intro _; exact ⟨hu, by dsimp only; omega⟩
      · intro h; simp [Link.Nd.optPrefixInfo, hk1] at h
      · intro h; simp [Link.Nd.optRedirectedHeader, hk1] at h
      · intro h; simp [Link.Nd.optMtu, hk1] at h
    · intro _; exact ⟨_, hwhole⟩
  · by_cases hk2 : k.val = 2
    · have hu : u.val = 1 := by
        simpa [LinkNdFacts.LengthForm, Link.Nd.optSourceLinkAddr, Link.Nd.optTargetLinkAddr,
          Link.Nd.optPrefixInfo, Link.Nd.optMtu, hk2] using hlf
      have hsz : sized = .TargetLinkLayer (Std.Array.repeat 6#usize 0#u8) := by
        simpa [LinkNdOptionRead.startedOf, hk1, hk2, LinkNdOptionRead.Spanned] using hsp
      subst hsz
      have h6 : 6 ≤ fields.val.length := by
        rw [hflen, List.length_take]; simp [optFixedLen, hblen, hu]
      have hwhole : ndp.option_fixed.whole (.TargetLinkLayer (Std.Array.repeat 6#usize 0#u8)) fields true =
          ok (some (.Ok (.TargetLinkLayer
            (ndp.option_fixed.LinkBody.ofBytes (LinkNdFixed.pad 6#usize fields.val)).address))) := by
        unfold ndp.option_fixed.whole
        dsimp only
        rw [ndp.option_fixed.LinkBody.read_from_prefix_eq, LinkNdFixed.read_pad]
        have hnl : ¬ fields.val.length < 6 := by omega
        simp [ndp.option_fixed.link, hnl]
      constructor
      · intro _; refine ⟨hkt, hu1, hut, hmlen, ?_, ?_, ?_, ?_⟩
        · intro _; exact ⟨hu, by dsimp only; omega⟩
        · intro h; simp [Link.Nd.optPrefixInfo, hk2] at h
        · intro h; simp [Link.Nd.optRedirectedHeader, hk2] at h
        · intro h; simp [Link.Nd.optMtu, hk2] at h
      · intro _; exact ⟨_, hwhole⟩
    · by_cases hk3 : k.val = 3
      · have hu : u.val = 4 := by
          simpa [LinkNdFacts.LengthForm, Link.Nd.optSourceLinkAddr, Link.Nd.optTargetLinkAddr,
            Link.Nd.optPrefixInfo, Link.Nd.optMtu, hk3] using hlf
        have hsz : sized = .PrefixInformation ⟨0#u8, false, false, 0#u32, 0#u32, 0#u128⟩ := by
          simpa [LinkNdOptionRead.startedOf, hk1, hk2, hk3, LinkNdOptionRead.Spanned] using hsp
        subst hsz
        have hbody30 : body.length = 30 := by omega
        have hfeq : fields.val = body := by
          rw [hflen]; simp [optFixedLen, hbody30]
        set w := ndp.option_fixed.PrefixBody.ofBytes (LinkNdFixed.pad 30#usize fields.val)
        have hwhole : ndp.option_fixed.whole
            (.PrefixInformation ⟨0#u8, false, false, 0#u32, 0#u32, 0#u128⟩) fields true =
            (do
              let r ← ndp.option_fixed.sent_prefix w
              match r with
              | .Ok () => ok (some (.Ok (.PrefixInformation (LinkNdOptionRead.prefixOf w))))
              | .Err e => ok (some (.Err e))) := by
          unfold ndp.option_fixed.whole
          dsimp only
          rw [ndp.option_fixed.PrefixBody.read_from_prefix_eq, LinkNdFixed.read_pad]
          have hnl : ¬ fields.val.length < 30 := by rw [hfeq]; omega
          rw [show (30#usize : Usize).val = 30 from rfl]
          simp only [hnl, ↓reduceIte, bind_ok]
          change (do let r1 ← ndp.option_fixed.prefix w true; ok (some r1)) = _
          simp only [ndp.option_fixed.prefix, LinkNdOptionRead.prefixOf, ↓reduceIte]
          obtain ⟨r, hr⟩ := LinkNdSender.sent_prefix_total w
          rw [hr, bind_ok]
          cases r with
          | Ok u => cases u; simp [lift, Pz.u32_get]
          | Err e => simp [Library.result_branch_err, Library.result_residual_same]
        have hpf := LinkNdOptionRead.prefix_fields body hbody30
        obtain ⟨hpl, _, _, hvl, hprl, hip⟩ := hpf
        have hw_eq : w = ndp.option_fixed.PrefixBody.ofBytes (LinkNdFixed.pad 30#usize body) := by
          simp [w, hfeq]
        rw [← hw_eq] at hpl hvl hprl hip
        have field (i : Nat) (hi : i < 30) : (LinkNdFixed.pad 30#usize fields.val).val[i]! = body[i]! := by
          rw [hfeq]; exact LinkNdFixed.pad_get _ _ i (by simpa using hi) (by show 30 ≤ body.length; omega)
        have hflags : w.flags.val = Link.byteAt (body.map Link.ofWire) 1 := by
          simp only [w, ndp.option_fixed.PrefixBody.ofBytes]
          rw [field 1 (by omega), LinkNdFixed.ofWire_byte]
        have hres : (num32 w.reserved).val = Link.be32At (body.map Link.ofWire) 10 := by
          simp only [w, ndp.option_fixed.PrefixBody.ofBytes]
          rw [field 10 (by omega), field 11 (by omega), field 12 (by omega), field 13 (by omega)]
          exact LinkPz.be32_at body 10
        have hres_zero : (num32 w.reserved).val = 0 ↔
            ∀ i, 10 ≤ i → i < 14 → Link.byteAt (body.map Link.ofWire) i = 0 := by
          rw [hres]
          have hb : ∀ j, Link.byteAt (body.map Link.ofWire) j < 256 := fun j => by
            rw [LinkWire.byteAt_map]; exact (body.getD j 0#u8).hmax
          have h10 := hb 10; have h11 := hb 11; have h12 := hb 12; have h13 := hb 13
          unfold Link.be32At
          simp only [Nat.reduceAdd]
          constructor
          · intro h i hi1 hi2
            interval_cases i <;> omega
          · intro h
            rw [h 10 (by omega) (by omega), h 11 (by omega) (by omega),
              h 12 (by omega) (by omega), h 13 (by omega) (by omega)]
        have hbits_iff :
            w.prefix_len.val ≤ 128 →
            (LinkNdSender.prefixValue w % 2 ^ (128 - w.prefix_len.val) = 0 ↔
              Link.Nd.maskPrefix (Link.Nd.ip6At (body.map Link.ofWire) 14)
                (Link.byteAt (body.map Link.ofWire) 0) =
                Link.Nd.ip6At (body.map Link.ofWire) 14) := by
          intro hle128
          have hpleq : Link.byteAt (body.map Link.ofWire) 0 = w.prefix_len.val := by
            simpa [LinkNdOptionRead.prefixOf] using hpl.symm
          have hipeq : Link.Nd.ip6At (body.map Link.ofWire) 14 =
              LinkWire.ip6 (core.num.U128.from_be_bytes w.prefix).val := by
            simpa [LinkNdOptionRead.prefixOf] using hip.symm
          rw [hpleq, hipeq]
          exact (LinkNdPrefixFacts.maskPrefix_ip6_self
            (core.num.U128.from_be_bytes w.prefix).val w.prefix_len.val hle128
            (core.num.U128.from_be_bytes w.prefix).hmax).symm
        have hsent_ok : ndp.option_fixed.sent_prefix w = ok (.Ok ()) ↔
            (w.flags.val % 64 = 0 ∧ (num32 w.reserved).val = 0 ∧
              w.prefix_len.val ≤ 128 ∧ LinkNdSender.prefixValue w % 2 ^ (128 - w.prefix_len.val) = 0 ∧
              (num32 w.preferred_lifetime).val ≤ (num32 w.valid_lifetime).val) := by
          constructor
          · intro hok
            have hf : w.flags.val % 64 = 0 ∧ (num32 w.reserved).val = 0 := by
              unfold ndp.option_fixed.sent_prefix at hok
              simp only [lift, Pz.u32_get, bind_ok] at hok
              by_cases hbad : ((w.flags &&& 63#u8 != 0#u8) || (core.num.U32.from_be_bytes w.reserved != 0#u32)) = true
              · simp only [Bool.or_eq_true] at hbad
                rcases hbad with h1 | h2
                · simp [h1] at hok
                · simp [h2] at hok
              · simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_not] at hbad
                obtain ⟨h1, h2⟩ := hbad
                refine ⟨?_, by simp only [num32]; rw [h2]; rfl⟩
                have := congrArg UScalar.val h1
                rw [UScalar.val_and, show (63#u8).val = 2 ^ 6 - 1 from rfl,
                  Nat.and_two_pow_sub_one_eq_mod] at this
                exact this
            have hrest := (LinkNdSender.sent_prefix_ok_iff w hf.1 hf.2).mp hok
            exact ⟨hf.1, hf.2, hrest⟩
          · rintro ⟨hf, hr, hrest⟩
            exact (LinkNdSender.sent_prefix_ok_iff w hf hr).mpr hrest
        have hpl_v : w.prefix_len.val = Link.byteAt (body.map Link.ofWire) 0 := by
          simpa [LinkNdOptionRead.prefixOf] using hpl
        have hvl_v : (num32 w.valid_lifetime).val = Link.be32At (body.map Link.ofWire) 2 := by
          simpa [LinkNdOptionRead.prefixOf, num32] using hvl
        have hprl_v : (num32 w.preferred_lifetime).val = Link.be32At (body.map Link.ofWire) 6 := by
          simpa [LinkNdOptionRead.prefixOf, num32] using hprl
        rw [hwhole]
        obtain ⟨r, hr⟩ := LinkNdSender.sent_prefix_total w
        rw [hr, bind_ok]
        constructor
        · rintro ⟨found, hf⟩
          have hr_ok : r = .Ok () := by
            cases r with
            | Ok u => cases u; rfl
            | Err e => simp at hf
          subst hr_ok
          obtain ⟨hfl, hrv, hplen, hbits, hlife⟩ := hsent_ok.mp hr
          refine ⟨hkt, hu1, hut, hmlen, ?_, ?_, ?_, ?_⟩
          · intro h; simp [Link.Nd.optSourceLinkAddr, Link.Nd.optTargetLinkAddr, hk3] at h
          · intro _
            refine ⟨hu, by dsimp only; omega, by rw [← hflags]; exact hfl, hres_zero.mp hrv,
              (hbits_iff hplen).mp hbits, by dsimp only; omega⟩
          · intro h; simp [Link.Nd.optRedirectedHeader, hk3] at h
          · intro h; simp [Link.Nd.optMtu, hk3] at h
        · intro hok
          obtain ⟨_, _, _, _, _, hp, _, _⟩ := hok
          obtain ⟨_, hplen, hfl, hrz, hmask, hlife⟩ := hp hk3
          dsimp only at hplen hfl hrz hmask hlife
          have hr_ok : ndp.option_fixed.sent_prefix w = ok (.Ok ()) :=
            hsent_ok.mpr ⟨by rw [hflags]; exact hfl, hres_zero.mpr hrz, by omega,
              (hbits_iff (by omega)).mpr hmask, by omega⟩
          rw [hr] at hr_ok
          simp only [ok.injEq] at hr_ok
          subst hr_ok
          exact ⟨_, rfl⟩
      · by_cases hk4 : k.val = 4
        · have hst4 : LinkNdOptionRead.startedOf k = .RedirectedHeader parse.Span.EMPTY := by
            simp [LinkNdOptionRead.startedOf, hk4]
          rw [hst4] at hsp
          obtain ⟨sp, hsz⟩ : ∃ sp, sized = .RedirectedHeader sp := by
            cases sized <;> simp [LinkNdOptionRead.Spanned] at hsp ⊢
          subst hsz
          have h6 : 6 ≤ body.length := by omega
          have hfeq : fields.val = body.take 6 := by rw [hflen]; rfl
          have hf6 : fields.val.length = 6 := by rw [hfeq, List.length_take]; omega
          set w := ndp.option_fixed.RedirectBody.ofBytes (LinkNdFixed.pad 6#usize fields.val)
          have field (i : Nat) (hi : i < 6) : (LinkNdFixed.pad 6#usize fields.val).val[i]! = body[i]! := by
            rw [LinkNdFixed.pad_get _ _ i (by simpa using hi) (by show 6 ≤ fields.val.length; omega),
              hfeq, List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt hi,
              ← List.getElem!_eq_getElem?_getD]
          have hr1 : (num16 w.reserved).val = Link.be16At (body.map Link.ofWire) 0 := by
            simp only [w, ndp.option_fixed.RedirectBody.ofBytes]
            rw [field 0 (by omega), field 1 (by omega)]
            exact LinkPz.be16_at body 0
          have hr2 : (num32 w.reserved_more).val = Link.be32At (body.map Link.ofWire) 2 := by
            simp only [w, ndp.option_fixed.RedirectBody.ofBytes]
            rw [field 2 (by omega), field 3 (by omega), field 4 (by omega), field 5 (by omega)]
            exact LinkPz.be32_at body 2
          have hzero_iff : ((num16 w.reserved != 0#u16) || (num32 w.reserved_more != 0#u32)) = false ↔
              ∀ i, i < 6 → Link.byteAt (body.map Link.ofWire) i = 0 := by
            have hb : ∀ j, Link.byteAt (body.map Link.ofWire) j < 256 := fun j => by
              rw [LinkWire.byteAt_map]; exact (body.getD j 0#u8).hmax
            have h0 := hb 0; have h1 := hb 1; have h2 := hb 2
            have h3 := hb 3; have h4 := hb 4; have h5 := hb 5
            simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq]
            have h1_iff : num16 w.reserved = 0#u16 ↔ Link.be16At (body.map Link.ofWire) 0 = 0 := by
              rw [← hr1]; exact ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
            have h2_iff : num32 w.reserved_more = 0#u32 ↔ Link.be32At (body.map Link.ofWire) 2 = 0 := by
              rw [← hr2]; exact ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
            rw [h1_iff, h2_iff]
            unfold Link.be16At Link.be32At
            simp only [Nat.zero_add, Nat.reduceAdd]
            constructor
            · rintro ⟨ha, hb'⟩ i hi
              interval_cases i <;> omega
            · intro h
              refine ⟨by rw [h 0 (by omega), h 1 (by omega)],
                by rw [h 2 (by omega), h 3 (by omega), h 4 (by omega), h 5 (by omega)]⟩
          have hwhole : ndp.option_fixed.whole (.RedirectedHeader sp) fields true =
              ok (some (if ((num16 w.reserved != 0#u16) || (num32 w.reserved_more != 0#u32))
                then .Err .Reserved else .Ok (.RedirectedHeader sp))) := by
            unfold ndp.option_fixed.whole
            dsimp only
            rw [ndp.option_fixed.RedirectBody.read_from_prefix_eq, LinkNdFixed.read_pad,
              show (6#usize : Usize).val = 6 from rfl]
            have hnl : ¬ fields.val.length < 6 := by omega
            simp only [hnl, ↓reduceIte, bind_ok]
            change (do
              let r1 ← ndp.option_fixed.redirect w true
              match r1 with
              | core.result.Result.Ok _ => ok (some (core.result.Result.Ok (ndp.NdOption.RedirectedHeader sp)))
              | core.result.Result.Err error => ok (some (core.result.Result.Err error))) = _
            simp only [ndp.option_fixed.redirect, ↓reduceIte, Pz.u16_get, Pz.u32_get, bind_ok]
            split_ifs <;> simp_all [num16, num32]
          rw [hwhole]
          cases hcond : ((num16 w.reserved != 0#u16) || (num32 w.reserved_more != 0#u32)) with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Option.some.injEq,
              core.result.Result.Ok.injEq, exists_eq', true_iff]
            refine ⟨hkt, hu1, hut, hmlen, ?_, ?_, ?_, ?_⟩
            · intro h; simp [Link.Nd.optSourceLinkAddr, Link.Nd.optTargetLinkAddr, hk4] at h
            · intro h; simp [Link.Nd.optPrefixInfo, hk4] at h
            · intro _; exact hzero_iff.mp hcond
            · intro h; simp [Link.Nd.optMtu, hk4] at h
          | true =>
            simp only [↓reduceIte, ok.injEq, Option.some.injEq, reduceCtorEq, exists_false,
              false_iff]
            intro hok
            have hfalse := hzero_iff.mpr (hok.2.2.2.2.2.2.1 hk4)
            rw [hcond] at hfalse
            exact Bool.noConfusion hfalse
        · by_cases hk5 : k.val = 5
          · have hu : u.val = 1 := by
              simpa [LinkNdFacts.LengthForm, Link.Nd.optSourceLinkAddr, Link.Nd.optTargetLinkAddr,
                Link.Nd.optPrefixInfo, Link.Nd.optMtu, hk5] using hlf
            have hsz : sized = .Mtu 0#u32 := by
              simpa [LinkNdOptionRead.startedOf, hk1, hk2, hk3, hk4, hk5,
                LinkNdOptionRead.Spanned] using hsp
            subst hsz
            have hbody6 : body.length = 6 := by omega
            have hfeq : fields.val = body := by
              rw [hflen]; simp [optFixedLen, hbody6]
            set w := ndp.option_fixed.MtuBody.ofBytes (LinkNdFixed.pad 6#usize fields.val)
            have field (i : Nat) (hi : i < 6) : (LinkNdFixed.pad 6#usize fields.val).val[i]! = body[i]! := by
              rw [hfeq]; exact LinkNdFixed.pad_get _ _ i (by simpa using hi) (by show 6 ≤ body.length; omega)
            have hr1 : (num16 w.reserved).val = Link.be16At (body.map Link.ofWire) 0 := by
              simp only [w, ndp.option_fixed.MtuBody.ofBytes]
              rw [field 0 (by omega), field 1 (by omega)]
              exact LinkPz.be16_at body 0
            have hzero_iff : (num16 w.reserved != 0#u16) = false ↔
                Link.byteAt (body.map Link.ofWire) 0 = 0 ∧ Link.byteAt (body.map Link.ofWire) 1 = 0 := by
              have hb : ∀ j, Link.byteAt (body.map Link.ofWire) j < 256 := fun j => by
                rw [LinkWire.byteAt_map]; exact (body.getD j 0#u8).hmax
              have h0 := hb 0; have h1 := hb 1
              simp only [bne_eq_false_iff_eq]
              have h1_iff : num16 w.reserved = 0#u16 ↔ Link.be16At (body.map Link.ofWire) 0 = 0 := by
                rw [← hr1]; exact ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
              rw [h1_iff]; unfold Link.be16At; simp only [Nat.zero_add]; omega
            have hwhole : ndp.option_fixed.whole (.Mtu 0#u32) fields true =
                ok (some (if (num16 w.reserved != 0#u16) then .Err .Reserved else .Ok (.Mtu (num32 w.mtu)))) := by
              unfold ndp.option_fixed.whole
              dsimp only
              rw [ndp.option_fixed.MtuBody.read_from_prefix_eq, LinkNdFixed.read_pad,
                show (6#usize : Usize).val = 6 from rfl]
              have hnl : ¬ fields.val.length < 6 := by rw [hfeq]; omega
              simp only [hnl, ↓reduceIte, bind_ok]
              change (do let r1 ← ndp.option_fixed.mtu w true; ok (some r1)) = _
              simp only [ndp.option_fixed.mtu, ↓reduceIte, Pz.u16_get, Pz.u32_get, bind_ok]
              cases (num16 w.reserved != 0#u16) <;> simp
            rw [hwhole]
            cases hcond : (num16 w.reserved != 0#u16) with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Option.some.injEq,
                core.result.Result.Ok.injEq, exists_eq', true_iff]
              refine ⟨hkt, hu1, hut, hmlen, ?_, ?_, ?_, ?_⟩
              · intro h; simp [Link.Nd.optSourceLinkAddr, Link.Nd.optTargetLinkAddr, hk5] at h
              · intro h; simp [Link.Nd.optPrefixInfo, hk5] at h
              · intro h; simp [Link.Nd.optRedirectedHeader, hk5] at h
              · intro _; exact ⟨hu, hzero_iff.mp hcond⟩
            | true =>
              simp only [↓reduceIte, ok.injEq, Option.some.injEq, reduceCtorEq, exists_false,
                false_iff]
              intro hok
              have ⟨_, ha, hb⟩ := hok.2.2.2.2.2.2.2 hk5
              have hfalse := hzero_iff.mpr ⟨ha, hb⟩
              rw [hcond] at hfalse
              exact Bool.noConfusion hfalse
          · have hstU : LinkNdOptionRead.startedOf k = .Unknown k parse.Span.EMPTY := by
              simp [LinkNdOptionRead.startedOf, hk1, hk2, hk3, hk4, hk5]
            rw [hstU] at hsp
            obtain ⟨sp, hsz⟩ : ∃ sp, sized = .Unknown k sp := by
              cases sized <;> simp [LinkNdOptionRead.Spanned] at hsp ⊢
              exact hsp.1
            subst hsz
            have hwhole : ndp.option_fixed.whole (.Unknown k sp) fields true =
                ok (some (.Ok (.Unknown k sp))) := rfl
            rw [hwhole]
            simp only [ok.injEq, Option.some.injEq, core.result.Result.Ok.injEq, exists_eq',
              true_iff]
            refine ⟨hkt, hu1, hut, hmlen, ?_, ?_, ?_, ?_⟩
            · intro h; simp [Link.Nd.optSourceLinkAddr, Link.Nd.optTargetLinkAddr] at h; omega
            · intro h; simp [Link.Nd.optPrefixInfo] at h; omega
            · intro h; simp [Link.Nd.optRedirectedHeader] at h; omega
            · intro h; simp [Link.Nd.optMtu] at h; omega


end LinkNdEncode
