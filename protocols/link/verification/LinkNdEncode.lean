import LinkNdReceive
import LinkNdInitial
import LinkNdEmitRfc
import LinkNdSender
import LinkNdOptionRfc
import CodecMeaning.Emit
import CodecMeaning.Pull

/-! # Encoding a whole ND message (`ndp::PutMessage`, RFC 4861 sections 4, 6.2, 7.2, 8.2, 9)

Proves `ndp.PutMessage.new` and `PutMessage`'s `Emit` implementation against
`Link.Nd.Encodes` in `LinkProtoSpec`:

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
      by_cases huse : (LinkNdOptions.headerKind h).uses.contains k.val = true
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

/-! ## `view.read` on `ndp.Message` with `sending = true` -/

abbrev rawInst := ndp.RawReceiver.Insts.Fictionet_proto_linkNdpReceiverView
abbrev parseInst := ndp.Message.Insts.Fictionet_codecParseParseEventError rawInst
abbrev ignoreInst := ndp.Ignore.Insts.Fictionet_codecViewView

theorem place_span_ok (place : view.Place) (sp : parse.Span) :
    ∃ sp', view.Place.span place sp = ok sp' := by
  unfold view.Place.span
  simp only [lift, bind_ok]
  exact ⟨_, rfl⟩

theorem place_bytes_ok (place : view.Place) (sp : parse.Span) :
    ∃ v, view.Place.bytes place sp = ok v := by
  unfold view.Place.bytes parse.Span.of
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get]
  split_ifs <;> simp only [bind_ok] <;> exact ⟨_, rfl⟩

/-- `Message.show` into `ndp.Ignore` always returns `ok ()` for option and end events. -/
theorem show_ignore_ok (s : ndp.Message ndp.RawReceiver) (ev : ndp.Event) (place : view.Place)
    (hnotH : ∀ h, ev ≠ .Header h) :
    parseInst.«show» ignoreInst s ev place () = ok () := by
  cases ev with
  | Header h => exact absurd rfl (hnotH h)
  | End => rfl
  | Option o =>
    cases o with
    | SourceLinkLayer _ =>
      unfold parseInst ndp.Message.Insts.Fictionet_codecParseParseEventError
      dsimp only
      unfold ndp.Message.Insts.Fictionet_codecParseParseEventError.show
      simp [LinkNdOptions.ignore_field, lift]
    | TargetLinkLayer _ =>
      unfold parseInst ndp.Message.Insts.Fictionet_codecParseParseEventError
      dsimp only
      unfold ndp.Message.Insts.Fictionet_codecParseParseEventError.show
      simp [LinkNdOptions.ignore_field, lift]
    | PrefixInformation _ =>
      unfold parseInst ndp.Message.Insts.Fictionet_codecParseParseEventError
      dsimp only
      unfold ndp.Message.Insts.Fictionet_codecParseParseEventError.show
      simp [LinkNdOptions.ignore_open, LinkNdOptions.ignore_field, LinkNdOptions.ignore_close, lift]
    | Mtu _ =>
      unfold parseInst ndp.Message.Insts.Fictionet_codecParseParseEventError
      dsimp only
      unfold ndp.Message.Insts.Fictionet_codecParseParseEventError.show
      simp [LinkNdOptions.ignore_field, lift]
    | RedirectedHeader sp =>
      obtain ⟨sp1, h1⟩ := place_span_ok place sp
      obtain ⟨v, h2⟩ := place_bytes_ok place sp1
      unfold parseInst ndp.Message.Insts.Fictionet_codecParseParseEventError
      dsimp only
      unfold ndp.Message.Insts.Fictionet_codecParseParseEventError.show
      simp [h1, h2, LinkNdOptions.ignore_field]
    | Unknown k sp =>
      obtain ⟨sp1, h1⟩ := place_span_ok place sp
      obtain ⟨v, h2⟩ := place_bytes_ok place sp1
      unfold parseInst ndp.Message.Insts.Fictionet_codecParseParseEventError
      dsimp only
      unfold ndp.Message.Insts.Fictionet_codecParseParseEventError.show
      simp [h1, h2, LinkNdOptions.ignore_open, LinkNdOptions.ignore_field, LinkNdOptions.ignore_close, lift]

/-- Invariant for `LawfulOn` of `ndp.Message ndp.RawReceiver` after the header. -/
def SendState (s : ndp.Message ndp.RawReceiver) : Prop :=
  s.receiver = none ∧ s.header_done = true ∧ s.ended = false

private theorem raw_answers_none : LinkNdRun.Answers rawInst none := fun _ h => by simp at h

/-- `Fields.byte` always terminates on any state. -/
private theorem fields_byte_total (f : ndp.option_fixed.Fields) (o : ndp.NdOption) (b : U8)
    (snd : Bool) : ∃ r f', ndp.option_fixed.Fields.byte f o b snd = ok (r, f') := by
  cases f with
  | Ignore => exact ⟨.Ok none, .Ignore, rfl⟩
  | Kind k => exact ⟨.Err .Cut, .Kind k, rfl⟩
  | Body a arr =>
    unfold ndp.option_fixed.Fields.byte
    dsimp only
    rw [LinkNdRun.fixed_max]
    by_cases hge : a ≥ 30#usize
    · exact ⟨.Err .Cut, .Body a arr, by simp [hge]⟩
    · simp only [hge, ↓reduceIte]
      have ha30 : a.val < 30 := by scalar_tac
      obtain ⟨x, back, hset, hback_eq⟩ : ∃ x back,
          Array.index_mut_usize arr a = ok (x, back) ∧ ∀ v, back v = arr.set a v := by
        refine ⟨arr.val[a.val]'(by simp; omega), arr.set a, ?_, fun _ => rfl⟩
        simp [Array.index_mut_usize, Array.index_usize,
          List.getElem?_eq_getElem (show a.val < arr.val.length by simp; omega)]
      obtain ⟨count, hcount, hcv⟩ :=
        Library.ok_of_spec (Usize.add_spec (x := a) (y := 1#usize) (by scalar_tac))
      obtain ⟨fl, hfl_eq, -, -⟩ := LinkNdRun.fixed_len_spec o
      simp only [hset, bind_ok, uncurry_apply_pair, hcount, hfl_eq]
      by_cases hlt : count < fl
      · exact ⟨.Ok none, .Body count (back b), by simp [hlt]⟩
      · simp only [hlt, ↓reduceIte]
        set arr1 := back b
        obtain ⟨sl, hsl⟩ : ∃ sl : Slice U8,
            core.array.Array.index
              (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8))
              arr1 { «end» := count } = ok sl := by
          have h1v : (1#usize : Usize).val = 1 := rfl
          have hc30 : count.val ≤ (30#usize : Usize).val := by
            show count.val ≤ 30; omega
          simp only [core.array.Array.index, core.ops.index.IndexSlice,
            core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index,
            Array.length_to_slice, hc30, ↓reduceIte]
          exact ⟨_, rfl⟩
        rw [hsl, bind_ok]
        obtain ⟨r, hr⟩ := LinkNdRun.option_whole_returns o sl snd
        rw [hr, bind_ok]
        cases r with
        | none => exact ⟨_, _, rfl⟩
        | some res => cases res <;> exact ⟨_, _, rfl⟩

private theorem finish_option_none (s : ndp.Message ndp.RawReceiver) (hrec : s.receiver = none)
    (o : ndp.NdOption) :
    ndp.Message.finish_option rawInst s o =
      ok (.Ok (), { s with
        option := o, option_have := 0#usize, option_fields := .Ignore,
        out := some (.Ok (.More (.Option o))) }) := by
  unfold ndp.Message.finish_option ndp.Message.delivered ndp.delivered
  simp [hrec]

/-- `mbyte` is total and preserves `SendState`. -/
theorem mbyte_send_total (s : ndp.Message ndp.RawReceiver) (hs : SendState s) (b : U8) :
    ∃ t, LinkNdRun.mbyte rawInst s b = ok t ∧ SendState t := by
  by_cases hdone : s.done = true
  · exact ⟨s, LinkNdRun.byte_full rawInst s b (Or.inl hdone), hs⟩
  by_cases hout : s.out.isSome = true
  · exact ⟨s, LinkNdRun.byte_full rawInst s b (Or.inr hout), hs⟩
  have hdone' : s.done = false := by cases h : s.done <;> simp_all
  have hout' : s.out = none := by cases h : s.out <;> simp_all
  by_cases hroom : s.total.val < MAX
  · obtain ⟨t1, ht1, hspec⟩ := LinkNdRun.byte_spec rawInst s b hdone' hout' hroom
    rw [hspec]
    simp only [hs.2.1, ↓reduceIte]
    set s1 := counted s b t1
    have hs1 : SendState s1 := ⟨hs.1, hs.2.1, hs.2.2⟩
    have hafter : ∀ s2 : ndp.Message ndp.RawReceiver, SendState s2 →
        ∃ (r : core.result.Result Unit ndp.Error) (s3 : ndp.Message ndp.RawReceiver), (do
          let o ← lift (Usize.checked_add s2.option_have 1#usize)
          let r1 ← core.option.Option.ok_or o ndp.Error.Length
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | .Continue val =>
            if (val >= 2#usize) && (val = s2.option_size) then do
              let (r2, self2) ← ndp.Message.finish_option rawInst { s2 with option_have := val } s2.option
              let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
              match cf2 with
              | .Continue _ => ok (core.result.Result.Ok (), self2)
              | .Break residual => do
                let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  Unit (core.convert.FromSame ndp.Error) residual
                ok (r3, self2)
            else ok (core.result.Result.Ok (), { s2 with option_have := val })
          | .Break residual => do
            let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Unit (core.convert.FromSame ndp.Error) residual
            ok (r2, s2)) = ok (r, s3) ∧ SendState s3 := by
      intro s2 hs2
      cases hc : Usize.checked_add s2.option_have 1#usize with
      | none =>
        exact ⟨.Err .Length, s2, by
          simp [lift, core.option.Option.ok_or, Library.result_branch_err,
            Library.result_residual_same], hs2⟩
      | some val =>
        simp only [lift, core.option.Option.ok_or, Library.result_branch_ok, bind_ok]
        split_ifs
        · rw [finish_option_none { s2 with option_have := val } hs2.1 s2.option, bind_ok]
          simp only [uncurry_apply_pair, Library.result_branch_ok, bind_ok]
          exact ⟨.Ok (), _, rfl, ⟨hs2.1, hs2.2.1, hs2.2.2⟩⟩
        · exact ⟨.Ok (), { s2 with option_have := val }, rfl, ⟨hs2.1, hs2.2.1, hs2.2.2⟩⟩
    have hkind : ∃ r s2, ndp.Message.option_kind rawInst s1 b = ok (r, s2) ∧ SendState s2 := by
      unfold ndp.Message.option_kind
      simp only [ndp.option_fixed.Fields.start, lift, bind_ok]
      cases hsub : Usize.checked_sub s1.total 1#usize with
      | none =>
        exact ⟨.Err .Length, { s1 with option_fields := .Kind b }, by
          simp [core.option.Option.ok_or, Library.result_branch_err, Library.result_residual_same], hs1⟩
      | some st =>
        simp only [core.option.Option.ok_or, Library.result_branch_ok, bind_ok]
        obtain ⟨rs, hrs⟩ := LinkNdRun.option_started_total s1.envelope.source s1.header b
        simp only [ndp.Message.option_started, hrs, bind_ok]
        cases rs with
        | Err e =>
          exact ⟨.Err e, { s1 with option_start := st, option_fields := .Kind b },
            by simp [Library.result_branch_err, Library.result_residual_same], hs1⟩
        | Ok started =>
          exact ⟨.Ok (), { s1 with option := started, option_start := st, option_fields := .Kind b },
            by simp [Library.result_branch_ok], hs1⟩
    have hlength : ∃ r s2, ndp.Message.option_length rawInst s1 b = ok (r, s2) ∧ SendState s2 := by
      unfold ndp.Message.option_length
      cases hf : s1.option_fields with
      | Kind k =>
        simp only [ndp.option_fixed.Fields.header, Library.result_branch_ok, bind_ok]
        obtain ⟨rz, hrz⟩ := LinkNdRun.option_sized_total s1.sending s1.header s1.option
          s1.option_start k b
        cases rz with
        | Err e =>
          refine ⟨.Err e, s1, ?_, hs1⟩
          simp [ndp.Message.option_sized, hrz, Library.result_branch_err, Library.result_residual_same]
        | Ok p =>
          obtain ⟨sized, size⟩ := p
          obtain ⟨f0, hf0⟩ := LinkNdRun.body_spec sized
          refine ⟨.Ok (), { s1 with option := sized, option_size := size, option_fields := f0 }, ?_, hs1⟩
          simp [ndp.Message.option_sized, hrz, Library.result_branch_ok, hf0]
      | Ignore =>
        exact ⟨.Err .Cut, s1, by
          simp [ndp.option_fixed.Fields.header, Library.result_branch_err, Library.result_residual_same], hs1⟩
      | Body a arr =>
        exact ⟨.Err .Cut, s1, by
          simp [ndp.option_fixed.Fields.header, Library.result_branch_err, Library.result_residual_same], hs1⟩
    have hbody : ∃ r s2, ndp.Message.option_body rawInst s1 b = ok (r, s2) ∧ SendState s2 := by
      unfold ndp.Message.option_body
      obtain ⟨r, f', hfb⟩ := fields_byte_total s1.option_fields s1.option b s1.sending
      simp only [hfb, bind_ok, uncurry_apply_pair]
      cases r with
      | Err e =>
        exact ⟨.Err e, { s1 with option_fields := f' }, by
          simp [Library.result_branch_err, Library.result_residual_same], ⟨hs1.1, hs1.2.1, hs1.2.2⟩⟩
      | Ok opt =>
        simp only [Library.result_branch_ok, bind_ok]
        cases opt with
        | none => exact ⟨.Ok (), { s1 with option_fields := f' }, rfl, ⟨hs1.1, hs1.2.1, hs1.2.2⟩⟩
        | some o' => exact ⟨.Ok (), { s1 with option := o', option_fields := f' }, rfl, ⟨hs1.1, hs1.2.1, hs1.2.2⟩⟩
    have hob : ∃ r s3, ndp.Message.option_byte rawInst s1 b = ok (r, s3) ∧ SendState s3 := by
      unfold ndp.Message.option_byte
      match hhv : s1.option_have.val with
      | 0 =>
        obtain ⟨r, s2, hk, hs2⟩ := hkind
        rw [hk, bind_ok]; simp only [uncurry_apply_pair]
        cases r with
        | Ok u => cases u; simp only [Library.result_branch_ok, bind_ok]; exact hafter s2 hs2
        | Err e => exact ⟨.Err e, s2, by simp [Library.result_branch_err, Library.result_residual_same], hs2⟩
      | 1 =>
        obtain ⟨r, s2, hl, hs2⟩ := hlength
        rw [hl, bind_ok]; simp only [uncurry_apply_pair]
        cases r with
        | Ok u => cases u; simp only [Library.result_branch_ok, bind_ok]; exact hafter s2 hs2
        | Err e => exact ⟨.Err e, s2, by simp [Library.result_branch_err, Library.result_residual_same], hs2⟩
      | _ + 2 =>
        obtain ⟨r, s2, hb, hs2⟩ := hbody
        rw [hb, bind_ok]; simp only [uncurry_apply_pair]
        cases r with
        | Ok u => cases u; simp only [Library.result_branch_ok, bind_ok]; exact hafter s2 hs2
        | Err e => exact ⟨.Err e, s2, by simp [Library.result_branch_err, Library.result_residual_same], hs2⟩
    obtain ⟨r, s3, hobs, hs3⟩ := hob
    rw [hobs, bind_ok]
    simp only [uncurry_apply_pair]
    cases r with
    | Ok _ => exact ⟨s3, rfl, hs3⟩
    | Err e => exact ⟨{ s3 with out := some (.Err e), done := true }, rfl, ⟨hs3.1, hs3.2.1, hs3.2.2⟩⟩
  · have hge : U32.rMax ≤ s.total.val := by
      unfold MAX at hroom
      show 4294967295 ≤ s.total.val
      omega
    refine ⟨{ s with out := some (.Err .Length), done := true }, ?_, ⟨hs.1, hs.2.1, hs.2.2⟩⟩
    unfold LinkNdRun.mbyte ndp.Message.Insts.Fictionet_codecParseBytewise.byte
    rw [LinkNdRun.full_spec]
    simp [hdone', hout', ndp.Message.advance_byte, LinkNdRun.max_message, hge]

/-- Pure byte transition on `SendState` via `mbyte_send_total`. -/
noncomputable def sendByte (s : ndp.Message ndp.RawReceiver) (b : U8) : ndp.Message ndp.RawReceiver :=
  open Classical in
  if hs : SendState s then Classical.choose (mbyte_send_total s hs b) else s

theorem sendByte_spec (s : ndp.Message ndp.RawReceiver) (hs : SendState s) (b : U8) :
    LinkNdRun.mbyte rawInst s b = ok (sendByte s b) ∧ SendState (sendByte s b) := by
  have heq : sendByte s b = Classical.choose (mbyte_send_total s hs b) := by
    unfold sendByte; exact dite_eq_left hs
  rw [heq]
  exact Classical.choose_spec (mbyte_send_total s hs b)

private theorem mbyte_send_monotone_full (s : ndp.Message ndp.RawReceiver) (hs : SendState s)
    (b : U8) (hf : (s.done || s.out.isSome) = true) :
    sendByte s b = s := by
  have ⟨hb, _⟩ := sendByte_spec s hs b
  have hfull : LinkNdRun.Full s := by simp only [Bool.or_eq_true] at hf; exact hf
  rw [LinkNdRun.byte_full rawInst s b hfull, ok.injEq] at hb
  exact hb.symm

/-- If `LinkNdRun.feed` leaves a non-full state, then `CodecInputProofs.feed` consumes the whole list
and reaches the same state. -/
theorem feed_open_eq (l : List U8) (s : ndp.Message ndp.RawReceiver) (hs : SendState s)
    (u : ndp.Message ndp.RawReceiver) (hfeed : LinkNdRun.feed rawInst s l = ok u)
    (hu : (u.done || u.out.isSome) = false) :
    CodecInputProofs.feed (fun x => x.done || x.out.isSome) sendByte s l = (u, []) := by
  induction l generalizing s with
  | nil =>
    simp only [LinkNdRun.feed_nil, ok.injEq] at hfeed; subst hfeed
    simp [CodecInputProofs.feed]
  | cons b bs ih =>
    have hsf : (s.done || s.out.isSome) = false := by
      cases h : (s.done || s.out.isSome) with
      | false => rfl
      | true =>
        have hfull : LinkNdRun.Full s := by simp only [Bool.or_eq_true] at h; exact h
        rw [LinkNdRun.feed_full rawInst s (b :: bs) hfull, ok.injEq] at hfeed
        subst hfeed; rw [h] at hu; exact Bool.noConfusion hu
    rw [LinkNdRun.feed_cons] at hfeed
    obtain ⟨hb, hsb⟩ := sendByte_spec s hs b
    rw [hb, bind_ok] at hfeed
    simp only [CodecInputProofs.feed, hsf, Bool.false_eq_true, ↓reduceIte]
    exact ih (sendByte s b) hsb hfeed

/-- If `LinkNdRun.feed` stays non-full through `front` and then steps on `last`,
`CodecInputProofs.feed` consumes all of `front ++ [last]`. -/
theorem feed_snoc_eq (front : List U8) (last : U8) (s v u : ndp.Message ndp.RawReceiver)
    (hs : SendState s) (hfront : LinkNdRun.feed rawInst s front = ok v)
    (hv : (v.done || v.out.isSome) = false)
    (hlast : LinkNdRun.mbyte rawInst v last = ok u) :
    CodecInputProofs.feed (fun x => x.done || x.out.isSome) sendByte s (front ++ [last]) = (u, []) := by
  have hsf := feed_open_eq front s hs v hfront hv
  have hvs : SendState v := by
    clear hsf
    induction front generalizing s with
    | nil => simp only [LinkNdRun.feed_nil, ok.injEq] at hfront; subst hfront; exact hs
    | cons b bs ih =>
      rw [LinkNdRun.feed_cons] at hfront
      obtain ⟨hb, hsb⟩ := sendByte_spec s hs b
      rw [hb, bind_ok] at hfront
      exact ih (sendByte s b) hsb hfront
  rw [CodecInputProofs.feed_cut, hsf]
  simp only [↓reduceIte, CodecInputProofs.feed, hv, Bool.false_eq_true]
  obtain ⟨hbl, _⟩ := sendByte_spec v hvs last
  rw [hlast, ok.injEq] at hbl
  rw [← hbl]

/-- One step of `run_option` when `receiver = none` either returns `(none, s)` or consumes one
complete option and leaves `out = some (.Ok (.More (.Option _)))` (`full = true`). -/
private theorem run_option_send (s : ndp.Message ndp.RawReceiver) (bytes : Slice U8)
    (hs : SendState s) (hnf : s.done = false) (hout : s.out = none) (hhave : s.option_have = 0#usize) :
    ∃ o u, ndp.Message.run_option rawInst s bytes = ok (o, u) ∧
      (o = none → u = s) ∧
      (∀ n, o = some n → 0 < n.val ∧ n.val ≤ bytes.val.length ∧
        CodecInputProofs.feed (fun x => x.done || x.out.isSome) sendByte s (bytes.val.take n.val) = (u, []) ∧
        (u.done || u.out.isSome) = true) := by
  have none_case : ndp.Message.run_option rawInst s bytes = ok (none, s) →
      ∃ o u, ndp.Message.run_option rawInst s bytes = ok (o, u) ∧ (o = none → u = s) ∧
        ∀ n, o = some n → 0 < n.val ∧ n.val ≤ bytes.val.length ∧
          CodecInputProofs.feed (fun x => x.done || x.out.isSome) sendByte s (bytes.val.take n.val) = (u, []) ∧
          (u.done || u.out.isSome) = true :=
    fun h => ⟨none, s, h, fun _ => rfl, by simp⟩
  by_cases hshort : bytes.val.length < 2
  · exact none_case (by simp [ndp.Message.run_option, show Slice.len bytes < 2#usize by scalar_tac])
  have hlong : ¬ (Slice.len bytes < 2#usize) := by scalar_tac
  obtain ⟨k, u, rest, hb⟩ : ∃ k u rest, bytes.val = k :: u :: rest := by
    match h : bytes.val with
    | [] => simp [h] at hshort
    | [_] => simp [h] at hshort
    | k :: u :: rest => exact ⟨k, u, rest, rfl⟩
  have hk : Slice.index_usize bytes 0#usize = ok k := by simp [Slice.index_usize, hb]
  have hu : Slice.index_usize bytes 1#usize = ok u := by simp [Slice.index_usize, hb]
  obtain ⟨rs, hst⟩ := option_started_total s.envelope.source s.header k
  rcases rs with started | e
  swap
  · exact none_case (by simp [ndp.Message.run_option, hlong, hk, hu, ndp.Message.option_started, hst])
  obtain ⟨rz, hsz⟩ := option_sized_total s.sending s.header started s.total k u
  rcases rz with ⟨sized, size⟩ | e
  swap
  · exact none_case (by simp [ndp.Message.run_option, hlong, hk, hu, ndp.Message.option_started, hst,
      ndp.Message.option_sized, hsz])
  by_cases hsmall : size.val < 8
  · exact none_case (by simp [ndp.Message.run_option, hlong, hk, hu, ndp.Message.option_started, hst,
      ndp.Message.option_sized, hsz, hsmall])
  have hbig : 8 ≤ size.val := by omega
  have hbigv : ¬ (size.val < 8) := by omega
  cases hadd : Usize.checked_add s.total size with
  | none =>
    exact none_case (by simp [ndp.Message.run_option, hlong, hk, hu, ndp.Message.option_started, hst,
      ndp.Message.option_sized, hsz, hbigv, lift, hadd])
  | some total =>
    have htotal := checked_add_some _ _ _ hadd
    have hr : U32.rMax = MAX := rfl
    by_cases hmax : MAX < total.val
    · exact none_case (by simp [ndp.Message.run_option, hlong, hk, hu, ndp.Message.option_started, hst,
        ndp.Message.option_sized, hsz, hbigv, lift, hadd, max_message, hr, hmax])
    have hfits : total.val ≤ MAX := by omega
    by_cases hlen : bytes.val.length < size.val
    · exact none_case (by simp [ndp.Message.run_option, hlong, hk, hu, ndp.Message.option_started, hst,
        ndp.Message.option_sized, hsz, hbigv, lift, hadd, max_message, hr,
        core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get,
        show ¬ (size ≤ bytes.length) by scalar_tac])
    have hlen' : size.val ≤ bytes.val.length := by omega
    obtain ⟨whole, hwv⟩ : ∃ w : Slice U8, w.val = bytes.val.take size.val :=
      ⟨Slice.from (bytes.val.take size.val) (by have := bytes.property; simp), Slice.from_val _ _⟩
    have hget : core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice U8) bytes
        { «end» := size } = ok (some whole) := by
      simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get,
        show size ≤ bytes.length by scalar_tac, ↓reduceIte]
      congr 2; apply Slice.ext; simp [hwv, List.slice]
    have hb2 : bytes.val.take size.val = k :: u :: (rest.take (size.val - 2)) := by
      rw [hb]
      obtain ⟨m, hm⟩ : ∃ m, size.val = m + 2 := ⟨size.val - 2, by omega⟩
      rw [hm]; rfl
    have hwhole_len : whole.val.length = size.val := by rw [hwv, List.length_take]; omega
    obtain ⟨body, hbv⟩ : ∃ b : Slice U8, b.val = rest.take (size.val - 2) :=
      ⟨Slice.from (rest.take (size.val - 2)) (by have := bytes.property; simp [hb] at *; omega),
        Slice.from_val _ _⟩
    have hget2 : core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice U8) whole
        { start := 2#usize } = ok (some body) := by
      simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get,
        show 2#usize ≤ whole.length by (show 2 ≤ whole.val.length; omega), ↓reduceIte]
      congr 2; apply Slice.ext; simp [hbv, hwv, hb2, Slice.drop]
    have hbody_len : body.val.length = size.val - 2 := by
      rw [hbv, List.length_take]; simp [hb] at hlen'; omega
    obtain ⟨fl, hfl, h30, -⟩ := fixed_len_spec sized
    by_cases hfit : size.val - 2 < fl.val
    · exact none_case (by
        have hnone : core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice U8) body
            { «end» := fl } = ok none := by
          simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get,
            show ¬ (fl ≤ body.length) by (show ¬ (fl.val ≤ body.val.length); omega)]
        simp [ndp.Message.run_option, hlong, hk, hu, ndp.Message.option_started, hst,
          ndp.Message.option_sized, hsz, hbigv, lift, hadd, max_message, hr, hget, hget2,
          hfl, hnone])
    have hfit' : fl.val ≤ size.val - 2 := by omega
    obtain ⟨fields, hfv⟩ : ∃ f : Slice U8, f.val = body.val.take fl.val :=
      ⟨Slice.from (body.val.take fl.val) (by have := body.property; simp), Slice.from_val _ _⟩
    have hget3 : core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice U8) body
        { «end» := fl } = ok (some fields) := by
      simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get,
        show fl ≤ body.length by (show fl.val ≤ body.val.length; omega), ↓reduceIte]
      congr 2; apply Slice.ext; simp [hfv, List.slice]
    obtain ⟨ow, how⟩ := option_whole_returns sized fields s.sending
    rcases ow with _ | (found | e)
    · exact none_case (by simp [ndp.Message.run_option, hlong, hk, hu, ndp.Message.option_started, hst,
        ndp.Message.option_sized, hsz, hbigv, lift, hadd, max_message, hr, hget, hget2,
        hfl, hget3, how])
    swap
    · exact none_case (by simp [ndp.Message.run_option, hlong, hk, hu, ndp.Message.option_started, hst,
        ndp.Message.option_sized, hsz, hbigv, lift, hadd, max_message, hr, hget, hget2,
        hfl, hget3, how])
    have hrd : ndp.Message.delivered rawInst s found = ok (.Ok (found, true)) := by
      simp [ndp.Message.delivered, ndp.delivered, hs.1]
    obtain ⟨cnt, hrun⟩ := LinkNdChecksum.run_ok s.sum whole
    rw [hwv] at hrun
    let final : ndp.Message ndp.RawReceiver := { s with
      sum := (bytes.val.take size.val).foldl ibyte s.sum
      total := total
      option := found
      option_have := 0#usize
      option_size := size
      option_start := s.total
      option_fields := .Ignore
      out := some (.Ok (.More (.Option found))) }
    refine ⟨some size, final, ?_, by simp, ?_⟩
    · simp [ndp.Message.run_option, hlong, hk, hu, ndp.Message.option_started, hst,
        ndp.Message.option_sized, hsz, hbigv, lift, hadd, max_message, hr, hfits, hget, hget2,
        hfl, hget3, how, hrd, hrun, final, hout]
    rintro n ⟨⟩
    refine ⟨by omega, hlen', ?_, by simp [final]⟩
    have h1 := take_snoc body.val (size.val - 3) (by omega)
    rw [show size.val - 3 + 1 = size.val - 2 by omega, List.take_of_length_le (by omega)] at h1
    set init := body.val.take (size.val - 3)
    set last := body.val.getD (size.val - 3) 0#u8
    have hsplit : bytes.val.take size.val = (k :: u :: init) ++ [last] := by
      rw [hb2, ← hbv, h1]; simp
    have hinit : init.length + 3 = size.val := by simp [init]; omega
    have hfields : fields.val = (init ++ [last]).take fl.val := by rw [← h1, hfv]
    obtain ⟨v, r, f2, hfv_feed, hvd, hvo, hvhd, hvh2, hvsz, hvtot, hvrec, hvhdr, hvsnd, hvenv, hvsum, hfb, hrg⟩ :=
      LinkNdDriveBytes.feed_upto_last rawInst s k u last init started sized found size fl fields
        hnf hout hs.2.1 hhave (by omega) hst hsz hbig hinit hfl (by omega) hfields how
    have hlast_byte : LinkNdRun.mbyte rawInst v last = ok final := by
      obtain ⟨t, ht, hlast_ok⟩ := LinkNdRun.byte_body_last rawInst v last r f2 found true
        hvd hvo hvhd hvh2 hvsz (by omega) hfb
        (by rw [hrg]; simp [ndp.delivered, hvrec, hs.1])
      obtain ⟨t', ht', hfo⟩ := LinkNdRun.feed_option rawInst s k u last init started sized found
        found size fl true fields hnf hout hs.2.1 hhave (by omega) hst hsz hbig hinit hfl
        (by omega) hfields how (by simp [ndp.delivered, hs.1])
      have htot_eq : t' = total := UScalar.eq_of_val_eq (by omega)
      have hcat : k :: u :: (init ++ [last]) = (k :: u :: init) ++ [last] := by simp
      have hfo_split : LinkNdRun.feed rawInst s (k :: u :: (init ++ [last])) = LinkNdRun.mbyte rawInst v last := by
        rw [hcat, LinkNdRun.feed_append, hfv_feed, bind_ok, LinkNdRun.feed_cons]
        cases LinkNdRun.mbyte rawInst v last <;> simp [LinkNdRun.feed_nil]
      rw [← hfo_split, hfo]
      congr 1
      simp only [final, htot_eq, hsplit, List.foldl_append, List.foldl_cons, List.foldl_nil, ↓reduceIte]
    rw [hsplit]
    exact feed_snoc_eq (k :: u :: init) last s v final hs hfv_feed (by simp [hvd, hvo]) hlast_byte

/-- `ndp.Message` is `CodecInputProofs.LawfulOn` `SendState`. -/
theorem send_lawful :
    CodecInputProofs.LawfulOn (ndp.Message.Insts.Fictionet_codecParseBytewise rawInst)
      (fun s => s.done || s.out.isSome) sendByte SendState where
  full_eq s _ := LinkNdRun.full_spec rawInst s
  byte_eq s hs b := (sendByte_spec s hs b).1
  run_eq s hs r hnf := by
    have hdone : s.done = false := by simp at hnf; exact hnf.1
    have hout : s.out = none := by
      simp only [Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hnf
      exact hnf.2
    unfold ndp.Message.Insts.Fictionet_codecParseBytewise
    dsimp only
    unfold ndp.Message.Insts.Fictionet_codecParseBytewise.run
    rw [ndp.Message.Insts.Fictionet_codecParseBytewise.run_loop]
    rw [LinkNdRun.full_spec]
    simp only [hnf, bind_ok]
    have hget0 : core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice U8) r
        { start := 0#usize } = ok (some r) := by
      simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get,
        show 0#usize ≤ r.length from by scalar_tac, ↓reduceIte]
      congr 2; apply Slice.ext; simp [Slice.drop]
    rw [hget0, bind_ok]
    simp only [hs.2.1, Bool.false_eq_true, ↓reduceIte]
    by_cases hhave : s.option_have = 0#usize
    · simp only [hhave, ↓reduceIte]
      obtain ⟨o, u, hro, hnone, hsome⟩ := run_option_send s r hs hdone hout hhave
      rw [hro, bind_ok]
      simp only [uncurry_apply_pair]
      cases o with
      | none =>
        rw [hnone rfl]
        exact ⟨0#usize, s, by simp, Nat.zero_le _, by simp [CodecInputProofs.feed]⟩
      | some size =>
        obtain ⟨hpos, hle, hfeed, hfull⟩ := hsome size rfl
        have hadd0 : 0#usize + size = ok size := by
          obtain ⟨t, ht, hv⟩ := Library.ok_of_spec (Usize.add_spec (x := 0#usize) (y := size) (by scalar_tac))
          have : t = size := UScalar.eq_of_val_eq (by simpa using hv)
          rwa [this] at ht
        refine ⟨size, u, ?_, hle, hfeed⟩
        simp only [bind_ok, uncurry_apply_pair, hadd0]
        rw [ndp.Message.Insts.Fictionet_codecParseBytewise.run_loop, LinkNdRun.full_spec]
        simp only [hfull, ↓reduceIte, bind_ok]
    · simp only [hhave, ↓reduceIte]
      exact ⟨0#usize, s, by simp, Nat.zero_le _, by simp [CodecInputProofs.feed]⟩
  byte_inv s hs b := (sendByte_spec s hs b).2

/-- Invariant between options during `PutMessage.new`'s `view.read` call. -/
structure BetweenSend (env : ndp.Envelope) (H : ndp.Header) (hdrBytes : Bytes)
    (options : Slice U8) (pos : Nat) (s : ndp.Message ndp.RawReceiver) : Prop where
  envelope : s.envelope = env
  receiver : s.receiver = none
  sending : s.sending = true
  done : s.done = false
  ended : s.ended = false
  out : s.out = none
  header_done : s.header_done = true
  have0 : s.option_have = 0#usize
  header : s.header = H
  total : s.total.val = hdrBytes.length + pos
  sum : Holds s.sum (LinkNdChecksum.pseudoStart env ++ hdrBytes ++ options.val.take pos)

/-- `CodecInputProofs.feed` from a non-full state consumes up to the first full state. -/
private theorem codec_feed_err_at (s : ndp.Message ndp.RawReceiver) (hs : SendState s)
    (pre : List U8) (b : U8) (post : List U8) (v t : ndp.Message ndp.RawReceiver) (e : ndp.Error)
    (hpre : LinkNdRun.feed rawInst s pre = ok v) (hvd : v.done = false) (hvo : v.out = none)
    (hb : LinkNdRun.mbyte rawInst v b = ok t) (ht : t.out = some (.Err e)) :
    CodecInputProofs.feed (fun x => x.done || x.out.isSome) sendByte s (pre ++ b :: post) =
      (t, post) := by
  have h1 := feed_snoc_eq pre b s v t hs hpre (by simp [hvd, hvo]) hb
  have hcat : pre ++ b :: post = (pre ++ [b]) ++ post := by simp
  rw [hcat, CodecInputProofs.feed_cut, h1]
  simp only [↓reduceIte]
  exact CodecInputProofs.feed_full _ _ t post (by simp [ht])

/-- Feeding body octets when `option_fixed.whole` returns `Err e` reaches `out = some (.Err e)`. -/
private theorem feed_body_whole_err (s : ndp.Message ndp.RawReceiver) (hs : SendState s)
    (k u : U8) (body tail : List U8) (started sized : ndp.NdOption) (size fl : Usize)
    (fields : Slice U8) (e : ndp.Error)
    (hnf : s.done = false) (hout : s.out = none) (hhave : s.option_have = 0#usize)
    (hroom : s.total.val + size.val ≤ MAX)
    (hstart : ndp.option_started s.envelope.source s.header k = ok (.Ok started))
    (hsized : ndp.option_sized s.sending s.header started s.total k u = ok (.Ok (sized, size)))
    (hbig : 8 ≤ size.val) (hblen : body.length + 2 = size.val)
    (hfl : ndp.option_fixed.fixed_len sized = ok fl) (h30 : fl.val ≤ 30)
    (hle : fl.val ≤ body.length) (hflpos : 0 < fl.val)
    (hfields : fields.val = body.take fl.val)
    (hwhole : ndp.option_fixed.whole sized fields s.sending = ok (some (.Err e))) :
    ∃ t rem', CodecInputProofs.feed (fun x => x.done || x.out.isSome) sendByte s (k :: u :: (body ++ tail)) =
      (t, rem') ∧ t.out = some (.Err e) := by
  obtain ⟨t1, ht1, hk⟩ := LinkNdRun.byte_kind rawInst s k started hnf hout hs.2.1 hhave (by omega) hstart
  obtain ⟨f0, hbody⟩ := LinkNdRun.body_spec sized
  obtain ⟨t2, ht2, hu⟩ := LinkNdRun.byte_length rawInst (afterKind s k t1 started) u k sized size f0
    hnf hout hs.2.1 rfl rfl (by show t1.val < MAX; omega)
    (by simpa [afterKind, counted] using hsized) hbig hbody
  have hf0_body : f0 = .Body 0#usize (Array.repeat 30#usize 0#u8) := by
    unfold ndp.option_fixed.Fields.body at hbody
    rw [hfl, bind_ok] at hbody
    have hne : fl ≠ 0#usize := fun h => by rw [h] at hflpos; simp at hflpos
    simpa [hne] using hbody.symm
  let pref := body.take (fl.val - 1)
  let b := body[fl.val - 1]'(by omega)
  let restBody := body.drop fl.val
  have hbody_split : body = pref ++ b :: restBody := by
    have h1 : body = body.take (fl.val - 1) ++ body.drop (fl.val - 1) := (List.take_append_drop _ _).symm
    rw [h1, List.drop_eq_getElem_cons (by omega), show fl.val - 1 + 1 = fl.val by omega]
  have hpref_len : pref.length = fl.val - 1 := by simp [pref]; omega
  obtain ⟨a1, arr, ha1v, harr, hrun⟩ := LinkNdRun.gather_run sized s.sending fl hfl h30
    pref 0#usize (Array.repeat 30#usize 0#u8) (by show 0 + pref.length < fl.val; omega)
  have ha1_val : a1.val = fl.val - 1 := by
    have h0 : (0#usize : Usize).val = 0 := rfl
    omega
  have hfrun : LinkNdRun.frun s.sending f0 sized pref = ok (.Ok (.Body a1 arr, sized)) := by
    rw [hf0_body]; exact hrun
  have h2val : (2#usize : Usize).val = 2 := rfl
  have ht2' : t2.val = s.total.val + 2 := by
    simp only [afterKind, counted] at ht2; omega
  obtain ⟨t3, c3, ht3, hc3, hmid⟩ := LinkNdRun.feed_mid rawInst pref
    (afterLength (afterKind s k t1 started) u t2 sized size f0)
    (.Body a1 arr) sized hnf hout hs.2.1
    (by show 2 ≤ (2#usize : Usize).val; omega)
    (by show (2#usize : Usize).val + pref.length < size.val; omega)
    (by show t2.val + pref.length ≤ MAX; omega)
    (by simpa [afterLength, afterKind, counted] using hfrun)
  set v := { (afterLength (afterKind s k t1 started) u t2 sized size f0) with
    sum := pref.foldl ibyte (afterLength (afterKind s k t1 started) u t2 sized size f0).sum
    total := t3
    option_have := c3
    option := sized
    option_fields := .Body a1 arr }
  have hpre_feed : LinkNdRun.feed rawInst s (k :: u :: pref) = ok v := by
    rw [LinkNdRun.feed_cons, hk, bind_ok, LinkNdRun.feed_cons, hu, bind_ok, hmid]
  have hlast_fields : ndp.option_fixed.Fields.byte v.option_fields v.option b v.sending = ok (.Err e, .Ignore) := by
    obtain ⟨sl_ga, hsl_ga, hga⟩ := LinkNdRun.gather_last sized b s.sending a1 fl arr hfl (by omega) h30
    have harr_take : sl_ga.val = fields.val := by
      rw [hsl_ga, hfields, show a1.val + 1 = fl.val by omega, show fl.val = (fl.val - 1) + 1 by omega]
      rw [LinkNdRun.take_snoc body (fl.val - 1) (by omega),
        show body.getD (fl.val - 1) 0#u8 = b from by simp [List.getD_eq_getElem?_getD, show fl.val - 1 < body.length by omega, b]]
      have harr30 : arr.val.length = 30 := by simp
      rw [ha1_val, LinkNdRun.take_set_succ arr.val (fl.val - 1) b (by omega)]
      rw [← ha1_val, harr]
      simp [pref, ha1_val]
    have hfl_eq : sl_ga = fields := Slice.ext _ _ harr_take
    rw [show v.option_fields = .Body a1 arr from rfl,
      show v.option = sized from rfl, show v.sending = s.sending from rfl, hga, hfl_eq, hwhole, bind_ok]
  obtain ⟨t, hb_err, hto⟩ := LinkNdDriveBytes.byte_body_err rawInst v b e .Ignore hnf hout hs.2.1
    (by simp only [v, afterLength, afterKind, counted] at hc3 ⊢; omega)
    (by simp only [v, afterLength, afterKind, counted] at ht3 ⊢; omega) hlast_fields
  refine ⟨t, restBody ++ tail, ?_, hto⟩
  have hcat : k :: u :: (body ++ tail) = (k :: u :: pref) ++ b :: (restBody ++ tail) := by
    rw [hbody_split]; simp [List.append_assoc]
  rw [hcat]
  exact codec_feed_err_at s hs (k :: u :: pref) b (restBody ++ tail) v t e hpre_feed hnf hout hb_err hto

/-- Feeding truncated body octets reaches either `out = some (.Err _)` or empties the input with
`option_have ≠ 0`. -/
private theorem feed_body_trunc (l : List U8) : ∀ (v : ndp.Message ndp.RawReceiver),
    SendState v → v.done = false → v.out = none → 2 ≤ v.option_have.val →
    v.option_have.val + l.length < v.option_size.val → v.total.val + l.length ≤ MAX →
    LinkNdDriveBytes.FieldsOk v.option v.option_fields →
    let (w, rem') := CodecInputProofs.feed (fun x => x.done || x.out.isSome) sendByte v l
    (∃ e, w.out = some (.Err e)) ∨ (rem' = [] ∧ w.done = false ∧ w.out = none ∧ w.option_have ≠ 0#usize) := by
  induction l with
  | nil =>
    intro v _ hnf hout hh2 _ _ _
    simp only [CodecInputProofs.feed]
    right; refine ⟨trivial, hnf, hout, fun h => by rw [h] at hh2; simp at hh2⟩
  | cons b bs ih =>
    intro v hv hnf hout hh2 hlt hroom hok
    obtain ⟨r, f, hF, hok2⟩ := LinkNdDriveBytes.fields_byte_ok v.option_fields v.option b v.sending hok
    have hvf : (v.done || v.out.isSome) = false := by simp [hnf, hout]
    simp only [CodecInputProofs.feed, hvf, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hbs, hvs⟩ := sendByte_spec v hv b
    rcases r with r1 | e
    · obtain ⟨t, c, ht, hc, hbyte⟩ := LinkNdRun.byte_body_mid rawInst v b r1 f hnf hout hv.2.1 hh2
        (by simp at hlt; omega) (by simp at hroom; omega) hF
      rw [hbyte, ok.injEq] at hbs
      rw [← hbs]
      exact ih _ (by rw [hbs]; exact hvs) hnf hout (by simp [afterBody, counted]; omega)
        (by simp [afterBody, counted] at *; omega) (by simp [afterBody, counted] at *; omega)
        (hok2 r1 rfl)
    · obtain ⟨t, hbe, hto⟩ := LinkNdDriveBytes.byte_body_err rawInst v b e f hnf hout hv.2.1
        hh2 (by simp at hroom; omega) hF
      rw [hbe, ok.injEq] at hbs
      rw [← hbs, CodecInputProofs.feed_full _ _ t bs (by simp [hto])]
      exact Or.inl ⟨e, hto⟩

/-- `Piece` validity strengthened to preserve `bytes` and `end`. -/
private def pieceValidOn (options : Slice U8) (p : fictionet_core.piece.Piece (Slice U8)) : Prop :=
  CodecMeaning.pieceValid id p ∧ p.bytes = options ∧ p.end = Slice.len options

private theorem piece_fifo_on (options : Slice U8) :
    CodecInputProofs.Fifo
      (fictionet_core.piece.Piece.Insts.Fictionet_codecMachineSourceU8
        parse.Borrowed.Insts.CoreConvertAsRefSliceU8)
      (CodecMeaning.pieceHeld id) (pieceValidOn options) where
  next_eq := by
    intro p ⟨⟨h1, h2⟩, hb, he⟩
    by_cases hlt : p.start.val < p.end.val
    · have hl := p.bytes.property
      have hc := Usize.checked_add_bv_spec p.start 1#usize
      rcases hca : Usize.checked_add p.start 1#usize with _ | st
      · rw [hca] at hc; simp at hc; scalar_tac
      · rw [hca] at hc
        obtain ⟨-, hst, -⟩ := hc
        rw [CodecMeaning.pieceHeld, CodecMeaning.slice_cons _ _ _ hlt h2]
        refine ⟨{ p with start := st }, ?_, ⟨⟨by simp at hst ⊢; omega, h2⟩, hb, he⟩, ?_⟩
        · have hne : ¬ (p.start ≥ p.end) := by
            intro hge; have := (UScalar.le_equiv _ _).mp hge; omega
          have hlt_len : p.start.val < p.bytes.val.length := by
            have h2' : p.end.val ≤ p.bytes.val.length := h2
            omega
          simp only [
            fictionet_core.piece.Piece.Insts.Fictionet_codecMachineSourceU8.next,
            fictionet_core.piece.Piece.take_byte,
            fictionet_core.piece.Piece.is_empty, hne, decide_false, Bool.false_eq_true,
            ↓reduceIte, bind_ok, CodecMeaning.borrowed_as_ref, core.slice.Slice.get,
            core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
            List.getElem?_eq_getElem hlt_len, lift, hca]
          rfl
        · simp only [CodecMeaning.pieceHeld]; simp at hst; rw [hst]
    · have heq : p.start.val = p.end.val := by omega
      have hh : CodecMeaning.pieceHeld id p = [] := by simp [CodecMeaning.pieceHeld, List.slice, heq]
      rw [hh]
      refine ⟨p, ?_, ⟨⟨h1, h2⟩, hb, he⟩, hh⟩
      have hge : p.start ≥ p.end := (UScalar.le_equiv _ _).mpr (by omega)
      simp [fictionet_core.piece.Piece.Insts.Fictionet_codecMachineSourceU8.next,
        fictionet_core.piece.Piece.take_byte, fictionet_core.piece.Piece.is_empty, hge]
  ready_eq := by
    intro p ⟨hp, _, _⟩
    obtain ⟨r, hr, hrv⟩ := CodecMeaning.piece_ready id
      parse.Borrowed.Insts.CoreConvertAsRefSliceU8 CodecMeaning.borrowed_as_ref p hp
    exact ⟨r, hr, hrv ▸ List.prefix_refl _⟩
  skip_eq := by
    intro p ⟨⟨h1, h2⟩, hb, he⟩ r hr n hn
    obtain ⟨r', hr', hrv⟩ := CodecMeaning.piece_ready id
      parse.Borrowed.Insts.CoreConvertAsRefSliceU8 CodecMeaning.borrowed_as_ref p ⟨h1, h2⟩
    have hr2 : fictionet_core.piece.Piece.Insts.Fictionet_codecMachineSourceU8.ready
        parse.Borrowed.Insts.CoreConvertAsRefSliceU8 p = ok r := hr
    rw [hr2] at hr'
    have hrr : r = r' := by simpa using hr'
    rw [← hrr] at hrv
    have hlen : r.val.length = p.end.val - p.start.val := by
      rw [hrv, CodecMeaning.pieceHeld]; simp only [List.slice, List.length_take, List.length_drop]; omega
    have hmax : p.end.val ≤ Usize.max := by scalar_tac
    obtain ⟨st, hst⟩ : ∃ st : Usize, core.num.Usize.saturating_add p.start
        (core.cmp.impls.OrdUsize.min n (core.num.Usize.saturating_sub p.end p.start)) = st := ⟨_, rfl⟩
    have hsum : st.val = p.start.val + n.val := by
      rw [← hst, Library.usize_sat_add_val, core.cmp.impls.OrdUsize.min_val, CodecMeaning.usize_sat_sub_val]
      omega
    refine ⟨{ p with start := st }, ?_, ⟨⟨by simp only; omega, h2⟩, hb, he⟩, ?_⟩
    · simp [fictionet_core.piece.Piece.Insts.Fictionet_codecMachineSourceU8.skip,
        fictionet_core.piece.Piece.skip, fictionet_core.piece.Piece.len, lift, hst]
    · simp only [CodecMeaning.pieceHeld]; rw [hsum, CodecMeaning.slice_drop]

/-- `view.read_loop` from `BetweenSend` checks `sendOpts` and accumulates the exact option octets
into `parser.sum`. -/
theorem view_read_loop_sending (env : ndp.Envelope) (H : ndp.Header) (hdrBytes : Bytes)
    (options : Slice U8) (hroom : hdrBytes.length + options.val.length ≤ MAX) :
    ∀ (k : Nat) (pos : Usize) (start : Usize) (s : ndp.Message ndp.RawReceiver)
      (res : core.result.Result Usize ndp.Error),
    options.val.length - pos.val = k → pos.val ≤ options.val.length →
    BetweenSend env H hdrBytes options pos.val s →
    ∃ r s', view.read_loop parseInst ignoreInst s options 0#usize () options pos (Slice.len options)
        start false false res = ok (r, s', ()) ∧
      match r with
      | .Ok _ => ∃ opts, sendOpts H env.source (options.val.drop pos.val) = some opts ∧
          Holds s'.sum (LinkNdChecksum.pseudoStart env ++ hdrBytes ++ options.val)
      | .Err _ => sendOpts H env.source (options.val.drop pos.val) = none := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro pos start s res hk hpos hb
    let piece : fictionet_core.piece.Piece (Slice U8) := ⟨options, pos, Slice.len options⟩
    have hvalid : pieceValidOn options piece := ⟨⟨by scalar_tac, le_refl _⟩, rfl, rfl⟩
    have hheld : CodecMeaning.pieceHeld id piece = options.val.drop pos.val := by
      simp [CodecMeaning.pieceHeld, piece, List.slice, List.take_of_length_le]
    have hsstate : SendState s := ⟨hb.receiver, hb.header_done, hb.ended⟩
    have hfifo := piece_fifo_on options
    obtain ⟨tick, s1, p1, hpull, ⟨hv1, hp1_bytes, hp1_end⟩, hfeed⟩ :=
      CodecInputProofs.pull_refines_on _ _ _ _ _ _ SendState send_lawful hfifo s hsstate 0#u64 piece hvalid
    rw [hheld] at hfeed
    have hstep_eq : ndp.Message.Insts.Fictionet_codecMachineSMU8.step rawInst
        (fictionet_core.piece.Piece.Insts.Fictionet_codecMachineSourceU8
          parse.Borrowed.Insts.CoreConvertAsRefSliceU8) s 0#u64
        { bytes := options, start := pos, «end» := Slice.len options } = ok (tick, s1, p1) := hpull
    -- Helper to close when `s1.out = some (.Err e)`
    have err_out : ∀ e, s1.out = some (.Err e) →
        sendOpts H env.source (options.val.drop pos.val) = none →
        ∃ r s', view.read_loop parseInst ignoreInst s options 0#usize () options pos (Slice.len options)
            start false false res = ok (r, s', ()) ∧
          match r with
          | .Ok _ => ∃ opts, sendOpts H env.source (options.val.drop pos.val) = some opts ∧
              Holds s'.sum (LinkNdChecksum.pseudoStart env ++ hdrBytes ++ options.val)
          | .Err _ => sendOpts H env.source (options.val.drop pos.val) = none := by
      intro e he hnone
      refine ⟨.Err e, { s1 with out := none }, ?_, hnone⟩
      rw [view.read_loop]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hstep_eq, bind_ok]
      simp only [uncurry_apply_pair]
      have hnext : ndp.Message.Insts.Fictionet_codecMachineSourceResultFedEventError.next rawInst s1 =
          ok (some (.Err e), { s1 with out := none }) := by
        simp [ndp.Message.Insts.Fictionet_codecMachineSourceResultFedEventError.next,
          core.option.Option.take, he]
      rw [hnext, bind_ok]
      simp only [uncurry_apply_pair, fictionet_core.piece.Piece.impl.start, lift, bind_ok]
      rw [view.read_loop]
      simp
    -- Helper to close when `p1` is empty, `s1.out = none`, `s1.done = false`, `s1.ended = false`, `s1.option_have ≠ 0`
    have cut_out : s1.out = none → s1.done = false → s1.ended = false → s1.header_done = true →
        s1.option_have ≠ 0#usize → CodecMeaning.pieceHeld id p1 = [] →
        sendOpts H env.source (options.val.drop pos.val) = none →
        ∃ r s', view.read_loop parseInst ignoreInst s options 0#usize () options pos (Slice.len options)
            start false false res = ok (r, s', ()) ∧
          match r with
          | .Ok _ => ∃ opts, sendOpts H env.source (options.val.drop pos.val) = some opts ∧
              Holds s'.sum (LinkNdChecksum.pseudoStart env ++ hdrBytes ++ options.val)
          | .Err _ => sendOpts H env.source (options.val.drop pos.val) = none := by
      intro ho hd he hhd hnz hemp hnone
      have hempty_ge : p1.start ≥ p1.end := by
        have h1 : p1.start.val ≤ p1.end.val := hv1.1
        have h2 : p1.end.val ≤ p1.bytes.val.length := hv1.2
        have h3 : (p1.bytes.val.slice p1.start.val p1.end.val).length = 0 := by
          simpa [CodecMeaning.pieceHeld] using congrArg List.length hemp
        simp only [List.slice, List.length_take, List.length_drop] at h3
        scalar_tac
      have hise : fictionet_core.piece.Piece.is_empty parse.Borrowed.Insts.CoreConvertAsRefSliceU8 p1 = ok true := by
        simp [fictionet_core.piece.Piece.is_empty, hempty_ge]
      refine ⟨.Err .Cut, s1, ?_, hnone⟩
      rw [view.read_loop]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hstep_eq, bind_ok]
      simp only [uncurry_apply_pair]
      have hnext : ndp.Message.Insts.Fictionet_codecMachineSourceResultFedEventError.next rawInst s1 = ok (none, s1) := by
        have hno : { s1 with out := none, ended := false } = s1 := by cases s1; simp_all
        simp [ndp.Message.Insts.Fictionet_codecMachineSourceResultFedEventError.next,
          core.option.Option.take, ho, he]
        exact hno
      rw [hnext, bind_ok]
      simp only [uncurry_apply_pair]
      rw [hise, bind_ok]
      have hend : ndp.Message.Insts.Fictionet_codecParseParseEventError.end rawInst s1 = ok (.Err .Cut, s1) := by
        simp [ndp.Message.Insts.Fictionet_codecParseParseEventError.end, hd, hhd,
          bne_iff_ne.mpr hnz]
      simp only [↓reduceIte, hend, bind_ok, uncurry_apply_pair,
        fictionet_core.piece.Piece.impl.start, lift]
      rw [view.read_loop]
      simp
    -- Now case-split on `options.val.drop pos.val`
    match hdrop : options.val.drop pos.val with
    | [] =>
      rw [hdrop, CodecInputProofs.feed] at hfeed
      obtain ⟨rfl, hemp⟩ := Prod.mk.inj hfeed
      have hempty_ge : p1.start ≥ p1.end := by
        have h1 : p1.start.val ≤ p1.end.val := hv1.1
        have h2 : p1.end.val ≤ p1.bytes.val.length := hv1.2
        have h3 : (p1.bytes.val.slice p1.start.val p1.end.val).length = 0 := by
          simpa [CodecMeaning.pieceHeld] using congrArg List.length hemp
        simp only [List.slice, List.length_take, List.length_drop] at h3
        scalar_tac
      have hise : fictionet_core.piece.Piece.is_empty parse.Borrowed.Insts.CoreConvertAsRefSliceU8 p1 = ok true := by
        simp [fictionet_core.piece.Piece.is_empty, hempty_ge]
      have htake_all : options.val.take pos.val = options.val := by
        have hge : options.val.length ≤ pos.val := List.drop_eq_nil_iff.mp hdrop
        exact List.take_of_length_le hge
      refine ⟨.Ok (core.num.Usize.saturating_add 0#usize p1.start),
          { s with done := true, ended := false }, ?_,
          ⟨[], by rw [sendOpts.eq_def], by simpa [htake_all] using hb.sum⟩⟩
      rw [view.read_loop]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hstep_eq, bind_ok]
      simp only [uncurry_apply_pair]
      have hnext1 : ndp.Message.Insts.Fictionet_codecMachineSourceResultFedEventError.next rawInst s = ok (none, s) := by
        have hno : { s with out := none, ended := false } = s := by
          have ho' := hb.out; have he' := hb.ended; cases s; simp_all
        simp [ndp.Message.Insts.Fictionet_codecMachineSourceResultFedEventError.next,
          core.option.Option.take, hb.out, hb.ended]
        exact hno
      rw [hnext1, bind_ok]
      simp only [uncurry_apply_pair]
      rw [hise, bind_ok]
      have hend : ndp.Message.Insts.Fictionet_codecParseParseEventError.end rawInst s =
          ok (.Ok (), { s with done := true, ended := true }) := by
        simp [ndp.Message.Insts.Fictionet_codecParseParseEventError.end,
          hb.done, hb.header_done, hb.have0, hb.sending]
      have hnext2 : ndp.Message.Insts.Fictionet_codecMachineSourceResultFedEventError.next rawInst
          { s with done := true, ended := true } =
          ok (some (.Ok (.Last .End)), { s with done := true, ended := false }) := by
        simp [ndp.Message.Insts.Fictionet_codecMachineSourceResultFedEventError.next,
          core.option.Option.take, hb.out]
      have hshow : ndp.Message.Insts.Fictionet_codecParseParseEventError.show rawInst ignoreInst
          { s with done := true, ended := false } .End
          { input := options, fed := 0#usize,
            «at» := { start := start, «end» := core.num.Usize.saturating_add 0#usize p1.start } } () =
          ok () :=
        show_ignore_ok { s with done := true, ended := false } .End
          { input := options, fed := 0#usize,
            «at» := { start := start, «end» := core.num.Usize.saturating_add 0#usize p1.start } }
          (fun _ h => by simp at h)
      simp only [↓reduceIte, hend, bind_ok, uncurry_apply_pair, hnext2,
        fictionet_core.piece.Piece.impl.start, lift, parse.Fed.is_last, parse.Fed.found, hshow]
      rw [view.read_loop]
      simp
    | [t] =>
      rw [hdrop] at err_out cut_out
      have hnone : sendOpts H env.source [t] = none := by rw [sendOpts.eq_def]
      have hroom1 : s.total.val < MAX := by
        have hlen := congrArg List.length hdrop
        simp only [List.length_drop, List.length_singleton] at hlen
        rw [hb.total]; omega
      have hst := LinkNdOptionRead.option_started_spec s.envelope.source s.header t
      rw [hb.envelope, hb.header] at hst
      by_cases hc : t.val = 1 ∧ env.source = 0#u128 ∧ LinkNdOptionRead.solicits H = true
      · have hst' : ndp.option_started s.envelope.source s.header t = ok (.Err .SourceLinkLayer) := by
          rw [hb.envelope, hb.header, hst]; simp [hc]
        obtain ⟨t1, hb1, hout1⟩ := LinkNdDriveBytes.byte_kind_err rawInst s t .SourceLinkLayer
          hb.done hb.out hb.header_done hb.have0 hroom1 hst'
        have hcf := codec_feed_err_at s hsstate [] t [] s t1 .SourceLinkLayer rfl hb.done hb.out hb1 hout1
        rw [hdrop] at hfeed
        simp only [List.nil_append] at hcf
        rw [hcf] at hfeed
        obtain ⟨rfl, _⟩ := Prod.mk.inj hfeed
        exact err_out .SourceLinkLayer hout1 hnone
      · have hst' : ndp.option_started s.envelope.source s.header t =
            ok (.Ok (LinkNdOptionRead.startedOf t)) := by
          rw [hb.envelope, hb.header, hst]; simp [hc]
        obtain ⟨t1, ht1, hk1⟩ := LinkNdRun.byte_kind rawInst s t _ hb.done hb.out hb.header_done
          hb.have0 hroom1 hst'
        have hcf := feed_snoc_eq [] t s s (afterKind s t t1 (LinkNdOptionRead.startedOf t)) hsstate
          rfl (by simp [hb.done, hb.out]) hk1
        rw [hdrop] at hfeed
        simp only [List.nil_append] at hcf
        rw [hcf] at hfeed
        obtain ⟨rfl, hemp⟩ := Prod.mk.inj hfeed
        exact cut_out (by simp [afterKind, counted, hb.out]) (by simp [afterKind, counted, hb.done])
          (by simp [afterKind, counted, hb.ended]) (by simp [afterKind, counted, hb.header_done])
          (by simp [afterKind, counted]) hemp.symm hnone
    | t :: u :: rest =>
      rw [hdrop] at err_out cut_out
      have hlen_drop : pos.val + (rest.length + 2) = options.val.length := by
        have := congrArg List.length hdrop; simp at this; omega
      have hroom1 : s.total.val < MAX := by rw [hb.total]; omega
      have hst := LinkNdOptionRead.option_started_spec s.envelope.source s.header t
      rw [hb.envelope, hb.header] at hst
      by_cases hc : t.val = 1 ∧ env.source = 0#u128 ∧ LinkNdOptionRead.solicits H = true
      · have hnone : sendOpts H env.source (t :: u :: rest) = none := by
          rw [sendOpts.eq_def]; simp [hc]
        have hst' : ndp.option_started s.envelope.source s.header t = ok (.Err .SourceLinkLayer) := by
          rw [hb.envelope, hb.header, hst]; simp [hc]
        obtain ⟨t1, hb1, hout1⟩ := LinkNdDriveBytes.byte_kind_err rawInst s t .SourceLinkLayer
          hb.done hb.out hb.header_done hb.have0 hroom1 hst'
        have hcf := codec_feed_err_at s hsstate [] t (u :: rest) s t1 .SourceLinkLayer rfl hb.done hb.out hb1 hout1
        rw [hdrop] at hfeed
        simp only [List.nil_append] at hcf
        rw [hcf] at hfeed
        obtain ⟨rfl, _⟩ := Prod.mk.inj hfeed
        exact err_out .SourceLinkLayer hout1 hnone
      · have hst' : ndp.option_started s.envelope.source s.header t =
            ok (.Ok (LinkNdOptionRead.startedOf t)) := by
          rw [hb.envelope, hb.header, hst]; simp [hc]
        obtain ⟨t1, ht1, hk1⟩ := LinkNdRun.byte_kind rawInst s t _ hb.done hb.out hb.header_done
          hb.have0 hroom1 hst'
        set a1 := afterKind s t t1 (LinkNdOptionRead.startedOf t)
        have ha1_feed : LinkNdRun.feed rawInst s [t] = ok a1 := by
          rw [LinkNdRun.feed_cons, hk1, bind_ok, LinkNdRun.feed_nil]
        have hroom2 : a1.total.val < MAX := by show t1.val < MAX; rw [ht1, hb.total]; omega
        by_cases hfit : s.total.val + 8 * u.val ≤ Usize.max
        · obtain ⟨rz, hrz, hrz_err, hrz_ok⟩ :=
            option_sized_sending_spec H (LinkNdOptionRead.startedOf t) s.total t u hfit
          by_cases hbadlen : u.val = 0 ∨ ¬ LinkNdFacts.LengthForm t.val u.val
          · have hnone : sendOpts H env.source (t :: u :: rest) = none := by
              rw [sendOpts.eq_def]
              simp only [hc, ↓reduceIte]
              rcases hbadlen with hu0 | hnlf
              · simp [hu0]
              · by_cases hu0 : u.val = 0
                · simp [hu0]
                · by_cases hgt : 8 * u.val - 2 > rest.length
                  · simp [hu0, hgt]
                  · simp only [hu0, hgt, ↓reduceIte]
                    suffices hfalse : optionSenderOkB ⟨t.val, u.val, (rest.take (8 * u.val - 2)).map Link.ofWire⟩ = false by
                      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
                    cases hB : optionSenderOkB ⟨t.val, u.val, (rest.take (8 * u.val - 2)).map Link.ofWire⟩ with
                    | false => rfl
                    | true =>
                      exfalso; apply hnlf
                      have hok := (optionSenderOkB_iff _).mp hB
                      refine ⟨?_, ?_⟩
                      · rintro (h1 | h2 | h5)
                        · exact (hok.2.2.2.2.1 (Or.inl h1)).1
                        · exact (hok.2.2.2.2.1 (Or.inr h2)).1
                        · exact (hok.2.2.2.2.2.2.2 h5).1
                      · intro h3; exact (hok.2.2.2.2.2.1 h3).1
            have hrz' : ndp.option_sized a1.sending a1.header a1.option a1.option_start t u = ok (.Err .OptionLength) := by
              simpa [a1, afterKind, counted, hb.sending, hb.header, hrz_err hbadlen] using hrz
            obtain ⟨t2, hb2, hout2⟩ := LinkNdDriveBytes.byte_length_err rawInst a1 u t .OptionLength
              hb.done hb.out hb.header_done rfl rfl hroom2 hrz'
            have hcf := codec_feed_err_at s hsstate [t] u rest a1 t2 .OptionLength ha1_feed hb.done hb.out hb2 hout2
            rw [hdrop] at hfeed
            simp only [List.cons_append, List.nil_append] at hcf
            rw [hcf] at hfeed
            obtain ⟨rfl, _⟩ := Prod.mk.inj hfeed
            exact err_out .OptionLength hout2 hnone
          · push Not at hbadlen
            obtain ⟨hu0, hlf⟩ := hbadlen
            obtain ⟨sized, size, hrz_ok_eq, hsize_val, hsp⟩ := hrz_ok hu0 hlf
            rw [hrz_ok_eq] at hrz
            have hrz' : ndp.option_sized a1.sending a1.header a1.option a1.option_start t u = ok (.Ok (sized, size)) := by
              simpa [a1, afterKind, counted, hb.sending, hb.header] using hrz
            have hbig8 : 8 ≤ size.val := by omega
            obtain ⟨f0, hf0⟩ := LinkNdRun.body_spec sized
            obtain ⟨t2, ht2, hu2⟩ := LinkNdRun.byte_length rawInst a1 u t sized size f0
              hb.done hb.out hb.header_done rfl rfl hroom2 hrz' hbig8 hf0
            set a2 := afterLength a1 u t2 sized size f0
            have ha2_feed : LinkNdRun.feed rawInst s [t, u] = ok a2 := by
              rw [LinkNdRun.feed_cons, hk1, bind_ok, LinkNdRun.feed_cons, hu2, bind_ok, LinkNdRun.feed_nil]
            by_cases htrunc : 8 * u.val - 2 > rest.length
            · have hnone : sendOpts H env.source (t :: u :: rest) = none := by
                rw [sendOpts.eq_def]; simp [hc, hu0, htrunc]
              have ha2_done : a2.done = false := hb.done
              have ha2_out : a2.out = none := hb.out
              have hopen := feed_open_eq [t, u] s hsstate a2 ha2_feed (by simp [ha2_done, ha2_out])
              have ha2_state : SendState a2 := ⟨hb.receiver, hb.header_done, hb.ended⟩
              have hcat : t :: u :: rest = [t, u] ++ rest := rfl
              rw [hdrop, hcat, CodecInputProofs.feed_cut, hopen] at hfeed
              simp only [↓reduceIte] at hfeed
              have hfok : LinkNdDriveBytes.FieldsOk a2.option a2.option_fields := by
                show LinkNdDriveBytes.FieldsOk sized f0
                exact LinkNdDriveBytes.fields_body_ok sized f0 hf0
              have h2v : (2#usize : Usize).val = 2 := rfl
              have ht2_val : t2.val = s.total.val + 2 := by
                simp only [a1, afterKind, counted] at ht2; omega
              have htr := feed_body_trunc rest a2 ha2_state ha2_done ha2_out
                (by show 2 ≤ (2#usize : Usize).val; omega)
                (by show (2#usize : Usize).val + rest.length < size.val; omega)
                (by show t2.val + rest.length ≤ MAX; rw [ht2_val, hb.total]; omega) hfok
              have hs1_state : SendState s1 := by
                have hpres : ∀ l x, SendState x →
                    SendState (CodecInputProofs.feed (fun z => z.done || z.out.isSome) sendByte x l).1 := by
                  intro l; induction l with
                  | nil => intro x hx; exact hx
                  | cons b bs ihb =>
                    intro x hx; simp only [CodecInputProofs.feed]
                    split_ifs
                    · exact hx
                    · exact ihb _ (sendByte_spec x hx b).2
                have := hpres rest a2 ha2_state
                rw [hfeed] at this; exact this
              have htr' : (∃ e, s1.out = some (.Err e)) ∨
                  (CodecMeaning.pieceHeld id p1 = [] ∧ s1.done = false ∧ s1.out = none ∧ s1.option_have ≠ 0#usize) := by
                have htr2 := htr
                generalize hfx : CodecInputProofs.feed (fun x => x.done || x.out.isSome) sendByte a2 rest = res at htr2 hfeed
                cases hfeed
                exact htr2
              rcases htr' with ⟨e, he⟩ | ⟨hemp, hd1, ho1, hnz⟩
              · exact err_out e he hnone
              · exact cut_out ho1 hd1 hs1_state.2.2 hs1_state.2.1 hnz hemp hnone
            · have hbody_le : 8 * u.val - 2 ≤ rest.length := by omega
              let body := rest.take (8 * u.val - 2)
              let tail := rest.drop (8 * u.val - 2)
              have hblen : body.length = 8 * u.val - 2 := by simp [body]; omega
              obtain ⟨fl, hfl, hflv⟩ := optFixedLen_spec sized
              have h30 : fl.val ≤ 30 := by
                cases sized <;> simp [optFixedLen] at hflv <;> omega
              have hfl_le_body : fl.val ≤ body.length := by
                rw [hblen, hflv]
                cases sized with
                | SourceLinkLayer _ =>
                  have : u.val = 1 := by
                    have h1 : t.val = 1 := by
                      by_contra hne
                      have hne2 : t.val ≠ 2 ∧ t.val ≠ 3 ∧ t.val ≠ 4 ∧ t.val ≠ 5 := by
                        constructor; · intro h; simp [LinkNdOptionRead.startedOf, h, LinkNdOptionRead.Spanned] at hsp
                        constructor; · intro h; simp [LinkNdOptionRead.startedOf, h, LinkNdOptionRead.Spanned] at hsp
                        constructor; · intro h; simp [LinkNdOptionRead.startedOf, h, LinkNdOptionRead.Spanned] at hsp
                        · intro h; simp [LinkNdOptionRead.startedOf, h, LinkNdOptionRead.Spanned] at hsp
                      simp [LinkNdOptionRead.startedOf, hne, hne2.1, hne2.2.1, hne2.2.2.1, hne2.2.2.2, LinkNdOptionRead.Spanned] at hsp
                    simpa [LinkNdFacts.LengthForm, Link.Nd.optSourceLinkAddr, Link.Nd.optTargetLinkAddr,
                      Link.Nd.optPrefixInfo, Link.Nd.optMtu, h1] using hlf
                  simp [optFixedLen]; omega
                | TargetLinkLayer _ => simp [optFixedLen]; omega
                | PrefixInformation _ =>
                  have h3 : t.val = 3 := by
                    by_contra hne
                    have hne' : t.val ≠ 1 ∧ t.val ≠ 2 ∧ t.val ≠ 4 ∧ t.val ≠ 5 := by
                      refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h; simp [LinkNdOptionRead.startedOf, h, LinkNdOptionRead.Spanned] at hsp)
                    simp [LinkNdOptionRead.startedOf, hne, hne'.1, hne'.2.1, hne'.2.2.1, hne'.2.2.2, LinkNdOptionRead.Spanned] at hsp
                  have : u.val = 4 := by
                    simpa [LinkNdFacts.LengthForm, Link.Nd.optSourceLinkAddr, Link.Nd.optTargetLinkAddr,
                      Link.Nd.optPrefixInfo, Link.Nd.optMtu, h3] using hlf
                  simp [optFixedLen]; omega
                | RedirectedHeader _ => simp [optFixedLen]; omega
                | Mtu _ => simp [optFixedLen]; omega
                | Unknown _ _ => simp [optFixedLen]
              let fields : Slice U8 := Slice.from (body.take fl.val) (by
                have := options.property
                have : (body.take fl.val).length ≤ options.val.length := by
                  simp [body]; omega
                omega)
              have hfields_val : fields.val = body.take fl.val := Slice.from_val _ _
              have hwhole_iff := whole_sending_iff t u sized s.total body hu0 hlf
                (by simpa [hsize_val] using hsp) hblen fields (by rw [hfields_val, hflv])
              let rawOpt : Link.Nd.RawOption := ⟨t.val, u.val, body.map Link.ofWire⟩
              cases hokB : optionSenderOkB rawOpt with
              | false =>
                have hnone : sendOpts H env.source (t :: u :: rest) = none := by
                  rw [sendOpts.eq_def]
                  simp only [hc, hu0, htrunc, ↓reduceIte]
                  change (if optionSenderOkB rawOpt then _ else none) = none
                  simp [hokB]
                have hnot_ok : ¬ Link.Nd.optionSenderOk rawOpt := by
                  intro h; have := (optionSenderOkB_iff rawOpt).mpr h; rw [hokB] at this; exact Bool.noConfusion this
                obtain ⟨ow, how⟩ := LinkNdRun.option_whole_returns sized fields true
                have hnot_some_ok : ∀ f, ow ≠ some (.Ok f) := by
                  intro f hf; subst hf; exact hnot_ok (hwhole_iff.mp ⟨f, how⟩)
                have hfl_pos : 0 < fl.val := by
                  by_contra h0
                  have hfl0 : fl.val = 0 := by omega
                  have hszU : ∃ k' sp, sized = .Unknown k' sp := by
                    cases sized <;> simp [optFixedLen] at hflv <;> try omega
                    exact ⟨_, _, rfl⟩
                  obtain ⟨k', sp, rfl⟩ := hszU
                  exact hnot_some_ok (.Unknown k' sp) (by
                    have : ndp.option_fixed.whole (.Unknown k' sp) fields true = ok (some (.Ok (.Unknown k' sp))) := rfl
                    rw [this, ok.injEq] at how; exact how.symm)
                have hsome_err : ∃ e, ow = some (.Err e) := by
                  cases ow with
                  | some r =>
                    cases r with
                    | Ok f => exact absurd rfl (hnot_some_ok f)
                    | Err e => exact ⟨e, rfl⟩
                  | none =>
                    -- `whole` returns `none` only when `fields.val.length < fl.val`, impossible!
                    exfalso
                    have hflen_eq : fields.val.length = fl.val := by rw [hfields_val, List.length_take]; omega
                    cases sized with
                    | SourceLinkLayer _ =>
                      have h6 : ¬ fields.val.length < 6 := by simp [optFixedLen] at hflv; omega
                      unfold ndp.option_fixed.whole at how; dsimp only at how
                      rw [ndp.option_fixed.LinkBody.read_from_prefix_eq, LinkNdFixed.read_pad,
                        show (6#usize : Usize).val = 6 from rfl] at how
                      simp [h6, ndp.option_fixed.link] at how
                    | TargetLinkLayer _ =>
                      have h6 : ¬ fields.val.length < 6 := by simp [optFixedLen] at hflv; omega
                      unfold ndp.option_fixed.whole at how; dsimp only at how
                      rw [ndp.option_fixed.LinkBody.read_from_prefix_eq, LinkNdFixed.read_pad,
                        show (6#usize : Usize).val = 6 from rfl] at how
                      simp [h6, ndp.option_fixed.link] at how
                    | PrefixInformation _ =>
                      have h30' : ¬ fields.val.length < 30 := by simp [optFixedLen] at hflv; omega
                      unfold ndp.option_fixed.whole at how; dsimp only at how
                      rw [ndp.option_fixed.PrefixBody.read_from_prefix_eq, LinkNdFixed.read_pad,
                        show (30#usize : Usize).val = 30 from rfl] at how
                      simp only [h30', ↓reduceIte, bind_ok] at how
                      change (do let r1 ← ndp.option_fixed.prefix _ true; ok (some r1)) = _ at how
                      simp only [ndp.option_fixed.prefix, ↓reduceIte] at how
                      obtain ⟨r, hr⟩ := LinkNdSender.sent_prefix_total _
                      rw [hr, bind_ok] at how
                      cases r with
                      | Ok u => cases u; simp [lift, Pz.u32_get] at how
                      | Err e => simp [Library.result_branch_err, Library.result_residual_same] at how
                    | RedirectedHeader sp =>
                      have h6 : ¬ fields.val.length < 6 := by simp [optFixedLen] at hflv; omega
                      unfold ndp.option_fixed.whole at how; dsimp only at how
                      rw [ndp.option_fixed.RedirectBody.read_from_prefix_eq, LinkNdFixed.read_pad,
                        show (6#usize : Usize).val = 6 from rfl] at how
                      simp only [h6, ↓reduceIte, bind_ok] at how
                      change (do
                        let r1 ← ndp.option_fixed.redirect _ true
                        match r1 with
                        | core.result.Result.Ok _ => ok (some (core.result.Result.Ok (ndp.NdOption.RedirectedHeader sp)))
                        | core.result.Result.Err error => ok (some (core.result.Result.Err error))) = _ at how
                      simp only [ndp.option_fixed.redirect, ↓reduceIte, Pz.u16_get, Pz.u32_get, bind_ok] at how
                      split_ifs at how <;> simp at how
                    | Mtu _ =>
                      have h6 : ¬ fields.val.length < 6 := by simp [optFixedLen] at hflv; omega
                      unfold ndp.option_fixed.whole at how; dsimp only at how
                      rw [ndp.option_fixed.MtuBody.read_from_prefix_eq, LinkNdFixed.read_pad,
                        show (6#usize : Usize).val = 6 from rfl] at how
                      simp only [h6, ↓reduceIte, bind_ok] at how
                      change (do let r1 ← ndp.option_fixed.mtu _ true; ok (some r1)) = _ at how
                      simp only [ndp.option_fixed.mtu, ↓reduceIte, Pz.u16_get, Pz.u32_get, bind_ok] at how
                      split_ifs at how <;> simp at how
                    | Unknown _ _ =>
                      simp [ndp.option_fixed.whole] at how
                obtain ⟨e, hew⟩ := hsome_err
                rw [hew] at how
                obtain ⟨t_err, rem', hcf, hto⟩ := feed_body_whole_err s hsstate t u body tail
                  (LinkNdOptionRead.startedOf t) sized size fl fields e hb.done hb.out hb.have0
                  (by rw [hb.total]; omega) hst'
                  (by simpa [hb.sending, hb.header] using hrz) hbig8 (by omega) hfl h30
                  hfl_le_body hfl_pos hfields_val (by simpa [hb.sending] using how)
                rw [hdrop, show rest = body ++ tail from (List.take_append_drop _ _).symm, hcf] at hfeed
                obtain ⟨rfl, _⟩ := Prod.mk.inj hfeed
                exact err_out e hto hnone
              | true =>
                obtain ⟨found, hfound⟩ := hwhole_iff.mpr ((optionSenderOkB_iff rawOpt).mp hokB)
                have hblen_pos : 0 < body.length := by omega
                have h1 := LinkNdRun.take_snoc body (size.val - 3) (by omega)
                rw [show size.val - 3 + 1 = size.val - 2 by omega, List.take_of_length_le (by omega)] at h1
                set init := body.take (size.val - 3)
                set last := body.getD (size.val - 3) 0#u8
                have hinit : init.length + 3 = size.val := by simp [init]; omega
                have hfields_init : fields.val = (init ++ [last]).take fl.val := by rw [← h1, hfields_val]
                obtain ⟨v, r_v, f2, hfv_feed, hvd, hvo, hvhd, hvh2, hvsz, hvtot, hvrec, hvhdr, hvsnd, hvenv, hvsum, hfb, hrg⟩ :=
                  LinkNdDriveBytes.feed_upto_last rawInst s t u last init (LinkNdOptionRead.startedOf t)
                    sized found size fl fields hb.done hb.out hb.header_done hb.have0 (by rw [hb.total]; omega)
                    hst' (by simpa [hb.sending, hb.header] using hrz) hbig8 hinit hfl (by omega)
                    hfields_init (by simpa [hb.sending] using hfound)
                obtain ⟨t_end, ht_end, hfo⟩ := LinkNdRun.feed_option rawInst s t u last init
                  (LinkNdOptionRead.startedOf t) sized found found size fl true fields
                  hb.done hb.out hb.header_done hb.have0 (by rw [hb.total]; omega)
                  hst' (by simpa [hb.sending, hb.header] using hrz) hbig8 hinit hfl (by omega)
                  hfields_init (by simpa [hb.sending] using hfound) (by simp [ndp.delivered, hb.receiver])
                obtain ⟨t_b, ht_b, hlast_ok⟩ := LinkNdRun.byte_body_last rawInst v last r_v f2 found true
                  hvd hvo hvhd hvh2 hvsz (by rw [hvtot, hb.total]; omega) hfb
                  (by rw [hrg]; simp [ndp.delivered, hvrec, hb.receiver])
                obtain ⟨sum_opt, hsum_opt⟩ : ∃ sum_opt, sum_opt = (t :: u :: (init ++ [last])).foldl ibyte s.sum :=
                  ⟨_, rfl⟩
                set s_opt := { s with
                  sum := sum_opt
                  total := t_end
                  option := found
                  option_have := 0#usize
                  option_size := size
                  option_start := s.total
                  option_fields := .Ignore
                  out := some (.Ok (.More (.Option found))) }
                have hlast_eq : LinkNdRun.mbyte rawInst v last = ok s_opt := by
                  have hcat : t :: u :: (init ++ [last]) = (t :: u :: init) ++ [last] := by simp
                  have hfo_split : LinkNdRun.feed rawInst s (t :: u :: (init ++ [last])) = LinkNdRun.mbyte rawInst v last := by
                    rw [hcat, LinkNdRun.feed_append, hfv_feed, bind_ok, LinkNdRun.feed_cons]
                    cases LinkNdRun.mbyte rawInst v last <;> simp [LinkNdRun.feed_nil]
                  rw [← hfo_split, hfo]
                  simp only [s_opt, hsum_opt, ↓reduceIte]
                have hcf_opt : CodecInputProofs.feed (fun x => x.done || x.out.isSome) sendByte s (t :: u :: rest) =
                    (s_opt, tail) := by
                  have hcat : t :: u :: rest = ((t :: u :: init) ++ [last]) ++ tail := by
                    rw [show rest = body ++ tail from (List.take_append_drop _ _).symm, h1]; simp
                  rw [hcat, CodecInputProofs.feed_cut,
                    feed_snoc_eq (t :: u :: init) last s v s_opt hsstate hfv_feed (by simp [hvd, hvo]) hlast_eq]
                  simp only [↓reduceIte]
                  exact CodecInputProofs.feed_full _ _ s_opt tail (by simp [s_opt])
                rw [hdrop, hcf_opt] at hfeed
                obtain ⟨rfl, hp1_held⟩ := Prod.mk.inj hfeed
                -- `p1` has `p1.bytes = options`, `p1.end = options.len`, and `p1.start.val = pos.val + size.val`!
                have hp1_start : p1.start.val = pos.val + size.val := by
                  have hlen_p1 : (CodecMeaning.pieceHeld id p1).length = tail.length :=
                    congrArg List.length hp1_held.symm
                  simp only [CodecMeaning.pieceHeld, hp1_bytes, hp1_end, List.slice,
                    List.length_take, List.length_drop, tail, id_eq] at hlen_p1
                  have hlen_opt : (Slice.len options).val = options.val.length := rfl
                  have h1' : p1.start.val ≤ options.val.length := by
                    have := hv1.1; rw [hp1_end, hlen_opt] at this; exact this
                  rw [hlen_opt] at hlen_p1
                  omega
                set s_next := { s_opt with out := none }
                have hopt_bytes : t :: u :: (init ++ [last]) = options.val.slice pos.val (pos.val + size.val) := by
                  have h1' : options.val.drop pos.val = (t :: u :: body) ++ tail := by
                    rw [hdrop, show rest = body ++ tail from (List.take_append_drop _ _).symm]; rfl
                  have htake_eq := congrArg (List.take size.val) h1'
                  have hlen_tub : (t :: u :: body).length = size.val := by simp [hblen, hsize_val]; omega
                  rw [List.take_append_of_le_length (by omega),
                    List.take_of_length_le (show (t :: u :: body).length ≤ size.val by omega)] at htake_eq
                  rw [← h1]
                  have hslice : options.val.slice pos.val (pos.val + size.val) = (options.val.drop pos.val).take size.val := by
                    simp [List.slice]
                  rw [hslice, htake_eq]
                have htake_next : options.val.take p1.start.val =
                    options.val.take pos.val ++ (t :: u :: (init ++ [last])) := by
                  rw [hp1_start, hopt_bytes]
                  have h1' := (List.take_append_drop pos.val (options.val.take (pos.val + size.val))).symm
                  rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take] at h1'
                  simpa [List.slice] using h1'
                have hb_next : BetweenSend env H hdrBytes options p1.start.val s_next :=
                  { envelope := hb.envelope
                    receiver := hb.receiver
                    sending := hb.sending
                    done := hb.done
                    ended := hb.ended
                    out := rfl
                    header_done := hb.header_done
                    have0 := rfl
                    header := hb.header
                    total := by show t_end.val = hdrBytes.length + p1.start.val; rw [ht_end, hb.total, hp1_start]; omega
                    sum := by
                      have hfold := CodecMeaning.holds_foldl (t :: u :: (init ++ [last])) s.sum _ hb.sum
                      change Holds sum_opt _
                      rw [hsum_opt, htake_next, ← List.append_assoc]
                      exact hfold }
                have hpos_next : p1.start.val ≤ options.val.length := by rw [hp1_start]; omega
                have hlt_k : options.val.length - p1.start.val < k := by rw [hp1_start, ← hk]; omega
                let used := core.num.Usize.saturating_add 0#usize p1.start
                obtain ⟨r_rec, s_rec, hrec_eq, hrec_spec⟩ :=
                  ih (options.val.length - p1.start.val) hlt_k p1.start used s_next (.Ok used) rfl hpos_next hb_next
                have hdrop_next : options.val.drop p1.start.val = tail := by
                  have h1' : options.val.drop (pos.val + size.val) = (options.val.drop pos.val).drop size.val := by
                    rw [List.drop_drop]
                  rw [hp1_start, h1', hdrop]
                  have : size.val = (8 * u.val - 2) + 2 := by omega
                  rw [this]; rfl
                refine ⟨r_rec, s_rec, ?_, ?_⟩
                · rw [view.read_loop]
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  rw [hstep_eq, bind_ok]
                  simp only [uncurry_apply_pair]
                  have hnext : ndp.Message.Insts.Fictionet_codecMachineSourceResultFedEventError.next rawInst s_opt =
                      ok (some (.Ok (.More (.Option found))), s_next) := by
                    simp [ndp.Message.Insts.Fictionet_codecMachineSourceResultFedEventError.next,
                      core.option.Option.take, s_opt, s_next]
                  have hshow : ndp.Message.Insts.Fictionet_codecParseParseEventError.show rawInst ignoreInst s_next
                      (.Option found)
                      { input := options, fed := 0#usize, «at» := { start := start, «end» := used } } () = ok () :=
                    show_ignore_ok s_next (.Option found) _ (fun _ h => by simp at h)
                  rw [hnext, bind_ok]
                  simp only [uncurry_apply_pair, fictionet_core.piece.Piece.impl.start, lift, bind_ok,
                    parse.Fed.is_last, parse.Fed.found, hp1_bytes, hp1_end]
                  rw [hshow, bind_ok]
                  exact hrec_eq
                · rw [sendOpts.eq_def]
                  simp only [hc, hu0, htrunc, ↓reduceIte]
                  rw [hdrop_next] at hrec_spec
                  have hokB' : optionSenderOkB ⟨t.val, u.val, (rest.take (8 * u.val - 2)).map Link.ofWire⟩ = true := hokB
                  cases r_rec with
                  | Ok v =>
                    obtain ⟨t_opts, ht_opts, hsum⟩ := hrec_spec
                    refine ⟨rawOpt :: t_opts, ?_, hsum⟩
                    have htail_eq : sendOpts H env.source (rest.drop (8 * u.val - 2)) = some t_opts := ht_opts
                    simp only [hokB', ↓reduceIte, htail_eq]; rfl
                  | Err e =>
                    have htail_eq : sendOpts H env.source (rest.drop (8 * u.val - 2)) = none := hrec_spec
                    simp only [hokB', ↓reduceIte, htail_eq]
        · -- Overflow: `s.total.val + 8 * u.val > Usize.max`
          have hmax_le : MAX ≤ Usize.max := LinkNdOptionRead.usize_large
          have hgt : 8 * u.val - 2 > rest.length := by rw [hb.total] at hfit; omega
          have hnone : sendOpts H env.source (t :: u :: rest) = none := by
            rw [sendOpts.eq_def]
            by_cases hu0 : u.val = 0
            · simp [hc, hu0]
            · simp [hc, hu0, hgt]
          obtain ⟨e, he⟩ := option_sized_overflow H (LinkNdOptionRead.startedOf t) s.total t u hfit
          have he' : ndp.option_sized a1.sending a1.header a1.option a1.option_start t u = ok (.Err e) := by
            simpa [a1, afterKind, counted, hb.sending, hb.header] using he
          obtain ⟨t2, hb2, hout2⟩ := LinkNdDriveBytes.byte_length_err rawInst a1 u t e
            hb.done hb.out hb.header_done rfl rfl hroom2 he'
          have hcf := codec_feed_err_at s hsstate [t] u rest a1 t2 e ha1_feed hb.done hb.out hb2 hout2
          rw [hdrop] at hfeed
          simp only [List.cons_append, List.nil_append] at hcf
          rw [hcf] at hfeed
          obtain ⟨rfl, _⟩ := Prod.mk.inj hfeed
          exact err_out e hout2 hnone

/-! ## Checksum zeroing helper -/

theorem zeroChecksum_wire (c : U16) (H : ndp.Header) (opts : Bytes) :
    LinkNdChecksumFacts.zeroChecksum (LinkNdFixed.wireOf c H ++ opts) =
      LinkNdFixed.wireOf 0#u16 H ++ opts := by
  have hb0 : (0#u8 : U8) = Wire.byte 0 := rfl
  cases H <;>
    simp [LinkNdChecksumFacts.zeroChecksum, LinkNdEmitRfc.wire_rs, LinkNdEmitRfc.wire_ra,
      LinkNdEmitRfc.wire_ns, LinkNdEmitRfc.wire_na, LinkNdEmitRfc.wire_redirect,
      Wire.beBytes, hb0]

theorem checksumFor_wire_eq (ip : Link.Nd.IpFields) (c : U16) (H : ndp.Header) (opts : Bytes) :
    Link.Nd.checksumFor ip ((LinkNdFixed.wireOf c H ++ opts).map Link.ofWire) =
      65535 - Link.Nd.onesSum
        (Link.Nd.pseudoHeader ip.src ip.pseudoDestination (LinkNdFixed.wireOf 0#u16 H ++ opts).length ++
          (LinkNdFixed.wireOf 0#u16 H ++ opts).map Link.ofWire) := by
  rw [LinkNdChecksumFacts.checksumFor_wire, zeroChecksum_wire]
  congr 3
  cases H <;> simp [LinkNdEmitRfc.wire_rs, LinkNdEmitRfc.wire_ra, LinkNdEmitRfc.wire_ns,
    LinkNdEmitRfc.wire_na, LinkNdEmitRfc.wire_redirect, Wire.beBytes]

/-! ## `view.read` entry point and `PutMessage::new` -/

theorem view_read_sending (env : ndp.Envelope) (H : ndp.Header) (hdrBytes : Bytes)
    (options : Slice U8) (hroom : hdrBytes.length + options.val.length ≤ MAX)
    (s : ndp.Message ndp.RawReceiver) (hb : BetweenSend env H hdrBytes options 0 s) :
    ∃ r s', view.read parseInst ignoreInst s options 0#usize () = ok (r, s', ()) ∧
      match r with
      | .Ok _ => ∃ opts, sendOpts H env.source options.val = some opts ∧
          Holds s'.sum (LinkNdChecksum.pseudoStart env ++ hdrBytes ++ options.val)
      | .Err _ => sendOpts H env.source options.val = none := by
  obtain ⟨r, s', heq, hspec⟩ := view_read_loop_sending env H hdrBytes options hroom
    options.val.length 0#usize 0#usize s (.Ok 0#usize) (by simp) (Nat.zero_le _) hb
  refine ⟨r, s', ?_, by simpa using hspec⟩
  unfold view.read parse.rest
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get,
    show 0#usize ≤ options.length from by scalar_tac, ↓reduceIte, bind_ok]
  have hdrop0 : Slice.drop options 0#usize = options := by
    apply Slice.ext; simp [Slice.drop]
  rw [hdrop0]
  simp only [fictionet_core.piece.Piece.new, CodecMeaning.borrowed_as_ref, bind_ok]
  exact heq

/-- Shared post-validation body of `ndp.PutMessage.new` (identical across all 6 branches). -/
private def putMessageBody (env : ndp.Envelope) (H : ndp.Header) (options : Slice U8) :
    Result (core.result.Result ndp.PutMessage ndp.Error) := do
  let b := Array.repeat 40#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut b)
  let (r2, s1) ← ndp.fixed.emit H 0#u16 s
  let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
  match cf2 with
  | .Continue val =>
    let i := Slice.len options
    let i1 ← ndp.MAX_MESSAGE
    let i2 ← i1 - val
    if i > i2 then ok (.Err .Length)
    else
      let i3 := Slice.len options
      let o ← lift (Usize.checked_add val i3)
      let r3 ← core.option.Option.ok_or o ndp.Error.Length
      let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf3 with
      | .Continue val1 =>
        let sum ← ndp.checksum env
        let b1 := to_slice_mut_back s1
        let s2 ← lift (Array.to_slice b1)
        let o1 ← core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice U8) s2 { «end» := val }
        let r4 ← core.option.Option.ok_or o1 ndp.Error.Length
        let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
        match cf4 with
        | .Continue val2 =>
          let (_, sum1) ← checksum.Internet.Insts.Fictionet_codecParseBytewise.run sum val2
          let r5 ← ndp.MessageRawReceiver.raw env
          let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
          match cf5 with
          | .Continue val3 =>
            let (r6, parser, _) ← view.read parseInst ignoreInst
              { val3 with sum := sum1, total := val, header := H, header_done := true, sending := true }
              options 0#usize ()
            let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r6
            match cf6 with
            | .Continue _ =>
              let r7 ← ndp.checksum_value parser.sum val1
              let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r7
              match cf7 with
              | .Continue val4 =>
                let (s3, to_slice_mut_back1) ← lift (Array.to_slice_mut b1)
                let (r8, s4) ← ndp.fixed.emit H val4 s3
                let cf8 ← core.result.Result.Insts.CoreOpsTry.branch r8
                match cf8 with
                | .Continue _ =>
                  let b2 := to_slice_mut_back1 s4
                  let pb ← emit.PutBytes.new options
                  ok (.Ok { header := b2, length := val, «at» := 0#usize, options := pb })
                | .Break residual =>
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    ndp.PutMessage (core.convert.FromSame ndp.Error) residual
              | .Break residual =>
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  ndp.PutMessage (core.convert.FromSame ndp.Error) residual
            | .Break residual =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                ndp.PutMessage (core.convert.FromSame ndp.Error) residual
          | .Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              ndp.PutMessage (core.convert.FromSame ndp.Error) residual
        | .Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            ndp.PutMessage (core.convert.FromSame ndp.Error) residual
      | .Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          ndp.PutMessage (core.convert.FromSame ndp.Error) residual
  | .Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      ndp.PutMessage (core.convert.FromSame ndp.Error) residual

private theorem putMessageBody_spec (env : ndp.Envelope) (H : ndp.Header) (options : Slice U8)
    (ip : Link.Nd.IpFields)
    (hsrc : Wire.beBytes 16 env.source.val = ip.src.toList.map Link.toWire)
    (hpdst : Wire.beBytes 16 (LinkNdChecksum.destination env).val = ip.pseudoDestination.toList.map Link.toWire) :
    ∃ r, putMessageBody env H options = ok r ∧
      match r with
      | .Ok pm =>
        env.hop_limit = 255#u8 ∧
        (LinkNdEmitRfc.kindOf H).fixedLen + options.val.length ≤ MAX ∧
        ∃ c : U16, ∃ opts,
          let W := LinkNdFixed.wireOf c H ++ options.val
          Writes ndp.PutMessage.Insts.Fictionet_codecEmitEmit pm W ∧
          sendOpts H env.source options.val = some opts ∧
          c.val = Link.Nd.checksumFor ip (W.map Link.ofWire)
      | .Err _ =>
        env.hop_limit ≠ 255#u8 ∨
        MAX < (LinkNdEmitRfc.kindOf H).fixedLen + options.val.length ∨
        sendOpts H env.source options.val = none := by
  let b := Array.repeat 40#usize 0#u8
  have hwlen_le40 : (LinkNdFixed.wireLen H).val ≤ 40 := by
    cases H <;> simp [LinkNdFixed.wireLen]
  have hkind_eq : (LinkNdFixed.wireLen H).val = (LinkNdEmitRfc.kindOf H).fixedLen :=
    LinkNdEmitRfc.wireLen_val H
  obtain ⟨s1, hemit0, hs1_val⟩ := LinkNdFixed.emit_spec H 0#u16 (Array.to_slice b)
  have hnot_lt : ¬ (Array.to_slice b).length < (LinkNdFixed.wireLen H).val := by
    simp only [b, Array.length_to_slice, show (40#usize : Usize).val = 40 from rfl]; omega
  simp only [hnot_lt, ↓reduceIte] at hemit0 hs1_val
  have hw0_len : (LinkNdFixed.wireOf 0#u16 H).length = (LinkNdFixed.wireLen H).val :=
    LinkNdFixed.wireOf_length 0#u16 H
  have hmax_val : (UScalar.cast .Usize core.num.U32.MAX).val = MAX := by
    have hbig := LinkNdOptionRead.usize_large
    rw [UScalar.cast_val_eq]
    have h32 : core.num.U32.MAX.val = MAX := rfl
    rw [h32]
    exact Nat.mod_eq_of_lt (by unfold MAX; scalar_tac)
  obtain ⟨maxSub, hsub_eq, hsub_val⟩ := Library.ok_of_spec
    (Usize.sub_spec (x := UScalar.cast .Usize core.num.U32.MAX) (y := LinkNdFixed.wireLen H)
      (by rw [hmax_val]; unfold MAX; omega))
  have hsub_nat : maxSub.val = MAX - (LinkNdFixed.wireLen H).val := by rw [hsub_val.1, hmax_val]
  by_cases htoo_big : Slice.len options > maxSub
  · refine ⟨.Err .Length, ?_, Or.inr (Or.inl (by
      have : maxSub.val < options.val.length := htoo_big
      omega))⟩
    unfold putMessageBody
    simp only [lift, bind_ok, Array.to_slice_mut, uncurry_apply_pair]
    rw [hemit0]
    simp only [bind_ok, uncurry_apply_pair, Library.result_branch_ok,
      LinkNdRun.max_message, hsub_eq, htoo_big, ↓reduceIte]
  · have hfits : (LinkNdEmitRfc.kindOf H).fixedLen + options.val.length ≤ MAX := by
      have : ¬ (maxSub.val < options.val.length) := htoo_big
      omega
    have hfits_usize : (LinkNdFixed.wireLen H).val + (Slice.len options).val ≤ Usize.max := by
      have hlen_opt : (Slice.len options).val = options.val.length := rfl
      have hbig := LinkNdOptionRead.usize_large
      have hsub_le : (LinkNdFixed.wireLen H).val + options.val.length ≤ MAX := by omega
      unfold MAX at hsub_le
      exact le_trans (by omega) hbig
    obtain ⟨tot, htot_eq, htot_val⟩ := CodecMeaning.checked_add_ok (LinkNdFixed.wireLen H) (Slice.len options) hfits_usize
    obtain ⟨sum0, hsum0_eq, hsum0_holds⟩ := LinkNdChecksum.checksum_spec env
    have hs1_len40 : s1.val.length = 40 := by
      rw [hs1_val, List.length_append, hw0_len, List.length_drop, Array.val_to_slice]
      simp [b]; omega
    let b1 : Array U8 40#usize := b.from_slice s1
    have hb1_val : b1.val = s1.val := by
      simp [b1, Array.from_slice, hs1_len40]
    have hb1_take : b1.val.take (LinkNdFixed.wireLen H).val = LinkNdFixed.wireOf 0#u16 H := by
      rw [hb1_val, hs1_val, ← hw0_len, List.take_left]
    let hdrSl : Slice U8 := Slice.from (LinkNdFixed.wireOf 0#u16 H) (by
      have := LinkNdOptionRead.usize_large; omega)
    have hget_hdr : core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice U8)
        (Array.to_slice b1) { «end» := LinkNdFixed.wireLen H } = ok (some hdrSl) := by
      have hle40 : (LinkNdFixed.wireLen H).val ≤ (40#usize : Usize).val := by
        show (LinkNdFixed.wireLen H).val ≤ 40; exact hwlen_le40
      simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get,
        Array.length_to_slice, hle40, ↓reduceIte]
      congr 2; apply Slice.ext
      simp only [hdrSl, Slice.from_val, List.slice, List.drop_zero, Nat.sub_zero, Array.val_to_slice, hb1_take]
    obtain ⟨_, hrun_hdr⟩ := LinkNdChecksum.run_ok sum0 hdrSl
    have hsum1_holds : Holds (hdrSl.val.foldl ibyte sum0) (LinkNdChecksum.pseudoStart env ++ LinkNdFixed.wireOf 0#u16 H) := by
      simpa [hdrSl] using CodecMeaning.holds_foldl hdrSl.val sum0 _ hsum0_holds
    obtain ⟨r5, hr5_eq, hr5_init⟩ := LinkNdInitial.raw_spec env
    cases r5 with
    | Err e =>
      obtain ⟨rfl, hhop⟩ := hr5_init
      refine ⟨.Err .HopLimit, ?_, Or.inl hhop⟩
      unfold putMessageBody
      simp only [lift, bind_ok, Array.to_slice_mut, uncurry_apply_pair]
      rw [hemit0]
      simp only [bind_ok, uncurry_apply_pair, Library.result_branch_ok,
        LinkNdRun.max_message, hsub_eq, htoo_big, ↓reduceIte, htot_eq, core.option.Option.ok_or,
        hsum0_eq]
      rw [show (Array.repeat 40#usize 0#u8).from_slice s1 = b1 from rfl, hget_hdr]
      simp only [bind_ok, Library.result_branch_ok, hrun_hdr,
        uncurry_apply_pair, hr5_eq, Library.result_branch_err, Library.result_residual_same]
    | Ok parser0 =>
      obtain ⟨hhop, hready⟩ := hr5_init
      obtain ⟨h_env, h_rec, _, _, _, _, _, _, h_have0, _, _, _, h_out, h_done, h_ended, _⟩ := hready
      let pStart : ndp.Message ndp.RawReceiver := { parser0 with
        sum := hdrSl.val.foldl ibyte sum0
        total := LinkNdFixed.wireLen H
        header := H
        header_done := true
        sending := true }
      have hb0 : BetweenSend env H (LinkNdFixed.wireOf 0#u16 H) options 0 pStart :=
        { envelope := h_env
          receiver := h_rec
          sending := rfl
          done := h_done
          ended := h_ended
          out := h_out
          header_done := rfl
          have0 := h_have0
          header := rfl
          total := by show (LinkNdFixed.wireLen H).val = (LinkNdFixed.wireOf 0#u16 H).length + 0; omega
          sum := by simpa using hsum1_holds }
      obtain ⟨r6, parser1, hread_eq, hread_spec⟩ :=
        view_read_sending env H (LinkNdFixed.wireOf 0#u16 H) options (by omega) pStart hb0
      cases r6 with
      | Err e =>
        refine ⟨.Err e, ?_, Or.inr (Or.inr hread_spec)⟩
        unfold putMessageBody
        simp only [lift, bind_ok, Array.to_slice_mut, uncurry_apply_pair]
        rw [hemit0]
        simp only [bind_ok, uncurry_apply_pair, Library.result_branch_ok,
          LinkNdRun.max_message, hsub_eq, htoo_big, ↓reduceIte, htot_eq, core.option.Option.ok_or,
          hsum0_eq]
        rw [show (Array.repeat 40#usize 0#u8).from_slice s1 = b1 from rfl, hget_hdr]
        simp only [bind_ok, Library.result_branch_ok, hrun_hdr, uncurry_apply_pair, hr5_eq]
        rw [hread_eq]
        simp only [bind_ok, uncurry_apply_pair, Library.result_branch_err,
          Library.result_residual_same]
      | Ok _ =>
        obtain ⟨opts, hopts, hsum_all⟩ := hread_spec
        have hlen_w0 : tot.val = (LinkNdFixed.wireOf 0#u16 H ++ options.val).length := by
          simp only [List.length_append, hw0_len, htot_val]; rfl
        have hmin4 : 4 ≤ (LinkNdFixed.wireOf 0#u16 H ++ options.val).length := by
          have : 8 ≤ (LinkNdEmitRfc.kindOf H).fixedLen := by
            cases H <;> simp [LinkNdEmitRfc.kindOf, Link.Nd.Kind.fixedLen]
          simp only [List.length_append, hw0_len]; omega
        obtain ⟨csum, hcsum_eq, hcsum_val⟩ := LinkNdChecksum.checksum_for_refines env ip
          parser1.sum tot (LinkNdFixed.wireOf 0#u16 H ++ options.val) hsrc hpdst
          (by rw [zeroChecksum_wire]; simpa [List.append_assoc] using hsum_all) hlen_w0 hmin4
        obtain ⟨s4, hemit1, hs4_val⟩ := LinkNdFixed.emit_spec H csum (Array.to_slice b1)
        have hnot_lt1 : ¬ (Array.to_slice b1).length < (LinkNdFixed.wireLen H).val := by
          simp only [Array.length_to_slice, show (40#usize : Usize).val = 40 from rfl]; omega
        simp only [hnot_lt1, ↓reduceIte] at hemit1 hs4_val
        have hwc_len : (LinkNdFixed.wireOf csum H).length = (LinkNdFixed.wireLen H).val :=
          LinkNdFixed.wireOf_length csum H
        have hs4_len40 : s4.val.length = 40 := by
          rw [hs4_val, List.length_append, hwc_len, List.length_drop, Array.val_to_slice]
          simp [b1, hb1_val, hs1_len40]; omega
        let b2 : Array U8 40#usize := b1.from_slice s4
        have hb2_val : b2.val = s4.val := by
          simp [b2, Array.from_slice, hs4_len40]
        let pm : ndp.PutMessage := {
          header := b2
          length := LinkNdFixed.wireLen H
          «at» := 0#usize
          options := ⟨options⟩ }
        have hpm_writes : Writes ndp.PutMessage.Insts.Fictionet_codecEmitEmit pm
            (LinkNdFixed.wireOf csum H ++ options.val) := by
          apply putMessage_writes
          refine ⟨Nat.zero_le _, hwlen_le40, ?_⟩
          simp only [pm, hb2_val, show (0#usize : Usize).val = 0 from rfl, List.drop_zero, hs4_val,
            ← hwc_len, List.take_left]
        have hcsum_rfc : csum.val =
            Link.Nd.checksumFor ip ((LinkNdFixed.wireOf csum H ++ options.val).map Link.ofWire) := by
          rw [hcsum_val, checksumFor_wire_eq, checksumFor_wire_eq]
        refine ⟨.Ok pm, ?_, hhop, hfits, csum, opts, hpm_writes, hopts, hcsum_rfc⟩
        unfold putMessageBody
        simp only [lift, bind_ok, Array.to_slice_mut, uncurry_apply_pair]
        rw [hemit0]
        simp only [bind_ok, uncurry_apply_pair, Library.result_branch_ok,
          LinkNdRun.max_message, hsub_eq, htoo_big, ↓reduceIte, htot_eq, core.option.Option.ok_or,
          hsum0_eq]
        rw [show (Array.repeat 40#usize 0#u8).from_slice s1 = b1 from rfl, hget_hdr]
        simp only [bind_ok, Library.result_branch_ok, hrun_hdr, uncurry_apply_pair, hr5_eq]
        rw [hread_eq]
        simp only [bind_ok, uncurry_apply_pair, Library.result_branch_ok, hcsum_eq]
        rw [hemit1]
        simp only [bind_ok, uncurry_apply_pair, Library.result_branch_ok, emit.PutBytes.new, pm, b2, b1, b]

private theorem or_mul_pow24 (P t : Nat) (ht : t < 2 ^ 24) :
    (P * 2 ^ 24) ||| t = P * 2 ^ 24 + t := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  by_cases hi : i < 24
  · have h0 : (P * 2 ^ 24).testBit i = false := by
      rw [Nat.mul_comm, Nat.testBit_two_pow_mul]; simp [show ¬ 24 ≤ i by omega]
    rw [h0, Bool.false_or, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ 24 = 2 ^ i * 2 ^ (24 - i) := by rw [← Nat.pow_add]; congr 1; omega
    have hdiv : (P * 2 ^ 24 + t) / 2 ^ i = P * 2 ^ (24 - i) + t / 2 ^ i := by
      rw [hpow, Nat.mul_left_comm, Nat.mul_add_div (Nat.two_pow_pos i), Nat.mul_comm]
    have heven : (P * 2 ^ (24 - i)) % 2 = 0 := by
      have h2 : 2 ^ (24 - i) = 2 * 2 ^ (23 - i) := by
        rw [show 24 - i = (23 - i) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      rw [h2, ← Nat.mul_assoc, Nat.mul_comm P 2, Nat.mul_assoc, Nat.mul_mod_right]
    rw [hdiv, Nat.add_mod, heven, Nat.zero_add, Nat.mod_mod]
  · have h0 : t.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le ht (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [h0, Bool.or_false, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ i = 2 ^ 24 * 2 ^ (i - 24) := by rw [← Nat.pow_add]; congr 1; omega
    have hdiv : (P * 2 ^ 24 + t) / 2 ^ i = (P * 2 ^ 24) / 2 ^ i := by
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        Nat.mul_comm P (2 ^ 24), Nat.mul_add_div (by decide : 0 < 2 ^ 24),
        Nat.div_eq_of_lt ht, Nat.add_zero, Nat.mul_div_cancel_left _ (by decide : 0 < 2 ^ 24)]
    rw [hdiv]

private theorem solicitedPrefix_byte (i : Nat) (hi : i < 13) :
    (20203800411157048776491156898303 / 256 ^ (12 - i)) % 256 =
      ([0xFF, 0x02, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x01, 0xFF].getD i (0 : UInt8)).toNat := by
  interval_cases i <;> decide +kernel

/-- The U128 formula `0xff02::1:ff00:0000 ||| (target &&& 0xffffff)` computes
`Link.Nd.solicitedNode` (RFC 4291 §2.7.1). -/
theorem solicitedNode_u128 (target : U128) :
    LinkWire.ip6 (338963523518870617245727861372719464448#u128 ||| (target &&& 16777215#u128)).val =
      Link.Nd.solicitedNode (LinkWire.ip6 target.val) := by
  have hval : (338963523518870617245727861372719464448#u128 ||| (target &&& 16777215#u128)).val =
      20203800411157048776491156898303 * 256 ^ 3 + target.val % 256 ^ 3 := by
    rw [UScalar.val_or, UScalar.val_and,
      show (16777215#u128 : U128).val = 2 ^ 24 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod,
      show (338963523518870617245727861372719464448#u128 : U128).val =
        20203800411157048776491156898303 * 2 ^ 24 from rfl]
    exact or_mul_pow24 20203800411157048776491156898303 (target.val % 2 ^ 24) (Nat.mod_lt _ (by decide))
  rw [hval]
  ext i hi
  have hi16 : i < 16 := hi
  simp only [Link.Nd.solicitedNode, Vector.getElem_ofFn, LinkWire.ip6_byte_val _ i hi16]
  have hlt : target.val % 256 ^ 3 < 256 ^ 3 := Nat.mod_lt _ (by decide)
  by_cases h13 : i < 13
  · have hpow : 256 ^ (15 - i) = 256 ^ 3 * 256 ^ (12 - i) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hdiv : (20203800411157048776491156898303 * 256 ^ 3 + target.val % 256 ^ 3) / 256 ^ (15 - i) =
        20203800411157048776491156898303 / 256 ^ (12 - i) := by
      rw [hpow, ← Nat.div_div_eq_div_mul,
        Nat.mul_comm 20203800411157048776491156898303 (256 ^ 3),
        Nat.mul_add_div (by decide : 0 < 256 ^ 3), Nat.div_eq_of_lt hlt, Nat.add_zero]
    rw [hdiv]
    simp only [h13, ↓reduceIte]
    exact solicitedPrefix_byte i h13
  · have hpow : 256 ^ 3 = 256 ^ (15 - i) * 256 ^ (i - 12) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hpos : 0 < 256 ^ (15 - i) := Nat.pow_pos (by decide)
    have hdiv1 : (20203800411157048776491156898303 * 256 ^ 3 + target.val % 256 ^ 3) / 256 ^ (15 - i) =
        20203800411157048776491156898303 * 256 ^ (i - 12) + (target.val % 256 ^ 3) / 256 ^ (15 - i) := by
      rw [hpow, Nat.mul_left_comm, Nat.mul_add_div hpos, Nat.mul_comm]
    have hdiv2 : target.val / 256 ^ (15 - i) =
        (target.val / 256 ^ 3) * 256 ^ (i - 12) + (target.val % 256 ^ 3) / 256 ^ (15 - i) := by
      calc target.val / 256 ^ (15 - i)
          = (256 ^ 3 * (target.val / 256 ^ 3) + target.val % 256 ^ 3) / 256 ^ (15 - i) := by
              rw [Nat.div_add_mod]
        _ = (256 ^ (15 - i) * (256 ^ (i - 12) * (target.val / 256 ^ 3)) + target.val % 256 ^ 3) /
              256 ^ (15 - i) := by rw [hpow, Nat.mul_assoc]
        _ = 256 ^ (i - 12) * (target.val / 256 ^ 3) + (target.val % 256 ^ 3) / 256 ^ (15 - i) :=
              Nat.mul_add_div hpos _ _
        _ = (target.val / 256 ^ 3) * 256 ^ (i - 12) + (target.val % 256 ^ 3) / 256 ^ (15 - i) := by
              rw [Nat.mul_comm]
    have hdvd : 256 ∣ 256 ^ (i - 12) := by
      rw [show i - 12 = (i - 13) + 1 by omega, Nat.pow_succ]
      exact Nat.dvd_mul_left 256 _
    obtain ⟨m, hm⟩ := hdvd
    have hmod : ∀ a b : Nat, (a * 256 ^ (i - 12) + b) % 256 = b % 256 := fun a b => by
      rw [hm, ← Nat.mul_assoc, Nat.mul_comm a 256, Nat.mul_assoc, Nat.mul_add_mod]
    have hstep : ((20203800411157048776491156898303 * 256 ^ 3 + target.val % 256 ^ 3) / 256 ^ (15 - i)) % 256 =
        (target.val / 256 ^ (15 - i)) % 256 := by
      rw [hdiv1, hdiv2, hmod, hmod]
    simp only [h13, ↓reduceIte]
    have hget : ((LinkWire.ip6 target.val).toList.getD i 0).toNat = (target.val / 256 ^ (15 - i)) % 256 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
        Vector.getElem_toList, LinkWire.ip6_byte_val _ i hi16]
    rw [hget]
    exact hstep

/-- Full soundness and refusal completeness of `ndp.PutMessage.new` against `Link.Nd.Encodes`. -/
theorem put_message_refines (env : ndp.Envelope) (H : ndp.Header) (options : Slice U8)
    (ip : Link.Nd.IpFields)
    (hsrc : ip.src = LinkWire.ip6 env.source.val)
    (hdst : ip.dst = LinkWire.ip6 env.destination.val)
    (hhop : ip.hopLimit = env.hop_limit.val)
    (hsrcB : Wire.beBytes 16 env.source.val = ip.src.toList.map Link.toWire)
    (hpdstB : Wire.beBytes 16 (LinkNdChecksum.destination env).val = ip.pseudoDestination.toList.map Link.toWire) :
    ∃ r, ndp.PutMessage.new env H options = ok r ∧
      match r with
      | .Ok pm =>
        env.hop_limit = 255#u8 ∧
        (LinkNdEmitRfc.kindOf H).fixedLen + options.val.length ≤ MAX ∧
        LinkNdAddressFacts.AddressValid (LinkNdEmitRfc.bodyOf H) ip.src ip.dst ∧
        ndp.sent_header H env = ok (.Ok ()) ∧
        (∀ target, H = .NeighborSolicitation target → env.source = 0#u128 →
          ip.dst = Link.Nd.solicitedNode (LinkNdEmitRfc.addr target)) ∧
        ∃ (c : U16) (opts : List Link.Nd.RawOption),
          let W := LinkNdFixed.wireOf c H ++ options.val
          let icmp := W.map Link.ofWire
          Writes ndp.PutMessage.Insts.Fictionet_codecEmitEmit pm W ∧
          icmp.length = (LinkNdEmitRfc.kindOf H).fixedLen + options.val.length ∧
          Link.byteAt icmp 0 = (LinkNdEmitRfc.kindOf H).type ∧
          Link.byteAt icmp 1 = 0 ∧
          Link.Nd.bodyOf (LinkNdEmitRfc.kindOf H) icmp = LinkNdEmitRfc.bodyOf H ∧
          icmp.drop (LinkNdEmitRfc.kindOf H).fixedLen = opts.flatMap Link.Nd.RawOption.bytes ∧
          Link.Nd.fixedReservedZero (LinkNdEmitRfc.kindOf H) icmp ∧
          Link.be16At icmp 2 = Link.Nd.checksumFor ip icmp ∧
          (∀ o ∈ opts, Link.Nd.optionSenderOk o) ∧
          (Link.Nd.isUnspecified ip.src = true → LinkNdOptionRead.solicits H = true →
            Link.Nd.hasOption opts Link.Nd.optSourceLinkAddr = false)
      | .Err _ =>
        (LinkNdEmitRfc.kindOf H).fixedLen + options.val.length ≤ MAX →
        ∀ (s : Link.Nd.Sender) (cause : Link.Nd.Cause) (opts : List Link.Nd.RawOption) (icmp : Link.Bytes),
          icmp.drop (LinkNdEmitRfc.kindOf H).fixedLen = options.val.map Link.ofWire →
          ¬ Link.Nd.Encodes s cause (LinkNdEmitRfc.bodyOf H) opts ip icmp := by
  have hbody_view : LinkNdValidate.bodyView H = LinkNdEmitRfc.bodyOf H := by
    cases H <;> simp [LinkNdValidate.bodyView, LinkNdEmitRfc.bodyOf, LinkNdEmitRfc.addr,
      LinkWire.ip6, Link.Nd.ip6At, Vector.ext_iff]
  have hkind_body : (LinkNdEmitRfc.bodyOf H).kind = LinkNdEmitRfc.kindOf H := by
    cases H <;> rfl
  -- Helper: show `ndp.PutMessage.new` equals `putMessageBody` once header validation passes.
  have hnew_body :
      ndp.validate_header H env = ok (.Ok ()) →
      ndp.sent_header H env = ok (.Ok ()) →
      (∀ target, H = .NeighborSolicitation target → env.source = 0#u128 →
        env.destination = (338963523518870617245727861372719464448#u128 ||| (target &&& 16777215#u128))) →
      ndp.PutMessage.new env H options = putMessageBody env H options := by
    intro hv hs hsol
    unfold ndp.PutMessage.new
    rw [hv, bind_ok, Library.result_branch_ok, bind_ok, hs, bind_ok, Library.result_branch_ok, bind_ok]
    dsimp only
    by_cases h0 : env.source = 0#u128
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]
      cases H with
      | NeighborSolicitation target =>
        dsimp only
        have hdst_eq := hsol target rfl h0
        have hstep1 : lift (target &&& 16777215#u128) = ok (target &&& 16777215#u128) := rfl
        have hstep2 : lift (338963523518870617245727861372719464448#u128 ||| (target &&& 16777215#u128)) =
            ok (338963523518870617245727861372719464448#u128 ||| (target &&& 16777215#u128)) := rfl
        rw [hstep1, bind_ok, hstep2, bind_ok, hdst_eq,
          ite_eq_right_of_eq_false _ _ (eq_false (by simp))]
        rfl
      | _ => rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]
      rfl
  -- Helper: `LinkWire.ip6 1 = Link.Nd.loopback`.
  have hlb1 : Link.Nd.isLoopback (LinkWire.ip6 1) = true := by decide
  -- Helper: derive `¬ Encodes` from `validate_header ≠ Ok ()`.
  have hval_refutes : ∀ e, ndp.validate_header H env = ok (.Err e) →
      ∀ s cause opts icmp, ¬ Link.Nd.Encodes s cause (LinkNdEmitRfc.bodyOf H) opts ip icmp := by
    intro e hv s cause opts icmp henc
    have hnot : ¬ LinkNdAddressFacts.AddressValid (LinkNdEmitRfc.bodyOf H) ip.src ip.dst := by
      intro hav
      rw [← hbody_view, hsrc, hdst] at hav
      have hok := (LinkNdValidate.validate_header_accepts H env).mpr hav
      rw [hv] at hok; simp at hok
    apply hnot
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hspec⟩ := henc
    cases H with
    | RouterSolicitation => trivial
    | RouterAdvertisement _ _ _ _ _ _ => exact hspec.2.1
    | NeighborSolicitation target => exact ⟨hspec.2.2.1, fun hu => (hspec.2.2.2.2.2.1 hu).2⟩
    | NeighborAdvertisement _ solicited _ target =>
      refine ⟨hspec.2.2.1, fun hsol => ?_⟩
      cases hm : Link.Nd.isMulticast ip.dst
      · rfl
      · have := hspec.2.2.2.1 hm; simp [hsol] at this
    | Redirect target dest =>
      obtain ⟨_, hll_src, _, hnm_dst, _, hcause⟩ := hspec
      refine ⟨hll_src, hnm_dst, ?_⟩
      cases cause with
      | redirects trigger hop targetMac =>
        obtain ⟨_, _, _, _, _, _, hhop_eq, _⟩ := hcause
        cases hop with
        | destination => exact Or.inr hhop_eq
        | router ll => exact Or.inl (hhop_eq.1 ▸ hhop_eq.2)
      | none => exact False.elim hcause
      | answers _ _ => exact False.elim hcause
      | answersRs _ _ => exact False.elim hcause
  -- Helper: derive `¬ Encodes` from `sent_header ≠ Ok ()`.
  have hsent_refutes : ∀ e, ndp.sent_header H env = ok (.Err e) →
      ∀ s cause opts icmp, ¬ Link.Nd.Encodes s cause (LinkNdEmitRfc.bodyOf H) opts ip icmp := by
    intro e hs s cause opts icmp henc
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hdu, hdl, hsl, _, hspec⟩ := henc
    have hd0 : env.destination ≠ 0#u128 := by
      intro h0; rw [h0] at hdst
      have : (0#u128).val = 0 := rfl
      rw [hdst, this, LinkNdAddressFacts.unspecified 0 (by decide)] at hdu; simp at hdu
    have hd1 : env.destination ≠ 1#u128 := by
      intro h1; rw [h1] at hdst
      have : (1#u128).val = 1 := rfl
      rw [hdst, this, hlb1] at hdl; simp at hdl
    have hs1 : env.source ≠ 1#u128 := by
      intro h1; rw [h1] at hsrc
      have : (1#u128).val = 1 := rfl
      rw [hsrc, this, hlb1] at hsl; simp at hsl
    cases H with
    | RouterSolicitation =>
      have hok := LinkNdSender.sent_header_others .RouterSolicitation env hd0 hd1 hs1
        (fun _ _ _ _ _ _ h => by simp at h) (by simp) (by simp)
      rw [hs] at hok; simp at hok
    | NeighborAdvertisement r sol ov t =>
      have hok := LinkNdSender.sent_header_others (.NeighborAdvertisement r sol ov t) env hd0 hd1 hs1
        (fun _ _ _ _ _ _ h => by simp at h) (by simp) (by simp)
      rw [hs] at hok; simp at hok
    | Redirect t d =>
      have hok := LinkNdSender.sent_header_others (.Redirect t d) env hd0 hd1 hs1
        (fun _ _ _ _ _ _ h => by simp at h) (by simp) (by simp)
      rw [hs] at hok; simp at hok
    | RouterAdvertisement hop managed other lifetime reachable retrans =>
      obtain ⟨_, _, _, hmax4, _, _, _, hlife, hreach, _⟩ := hspec
      have hr_le : reachable.val ≤ 3600000 := by
        by_cases hz : reachable.val = 0
        · omega
        · exact hreach reachable.val (by simp [hz])
      have hok := LinkNdSender.sent_header_accepts hop managed other lifetime reachable retrans env
        hd0 hd1 hs1 s.maxRtrAdvInterval hmax4 hlife hr_le
      rw [hs] at hok; simp at hok
    | NeighborSolicitation target =>
      have hne0 : target ≠ 0#u128 := by
        intro h0; subst h0
        have hu := hspec.2.2.2.1
        have haddr0 : LinkNdEmitRfc.addr 0#u128 = LinkWire.ip6 0 := by
          simp [LinkNdEmitRfc.addr, LinkWire.ip6, Link.Nd.ip6At, Vector.ext_iff]
        rw [haddr0, LinkNdAddressFacts.unspecified 0 (by decide)] at hu
        simp at hu
      have hne1 : target ≠ 1#u128 := by
        intro h1; subst h1
        have hl := hspec.2.2.2.2.1
        have haddr1 : LinkNdEmitRfc.addr 1#u128 = LinkWire.ip6 1 := by
          simp [LinkNdEmitRfc.addr, LinkWire.ip6, Link.Nd.ip6At, Vector.ext_iff]
        rw [haddr1, hlb1] at hl
        simp at hl
      have hok := LinkNdSender.sent_header_others (.NeighborSolicitation target) env hd0 hd1 hs1
        (fun _ _ _ _ _ _ h => by simp at h) (fun h => hne0 (by injection h)) (fun h => hne1 (by injection h))
      rw [hs] at hok; simp at hok
  -- Now run `validate_header`, `sent_header`, NS `source = 0` check, and `putMessageBody`!
  cases hval : LinkNdValidate.addressResult H env with
  | Err e =>
    have hv : ndp.validate_header H env = ok (.Err e) := by
      rw [LinkNdValidate.validate_header_total, hval]
    refine ⟨.Err e, ?_, fun _ s cause opts icmp _ => hval_refutes e hv s cause opts icmp⟩
    unfold ndp.PutMessage.new
    rw [hv, bind_ok, Library.result_branch_err, bind_ok]
    dsimp only
    rw [Library.result_residual_same]
  | Ok u =>
    cases u
    have hv : ndp.validate_header H env = ok (.Ok ()) := by
      rw [LinkNdValidate.validate_header_total, hval]
    have hav : LinkNdAddressFacts.AddressValid (LinkNdEmitRfc.bodyOf H) ip.src ip.dst := by
      rw [← hbody_view, hsrc, hdst]
      exact (LinkNdValidate.validate_header_accepts H env).mp hv
    obtain ⟨rs, hs⟩ : ∃ rs, ndp.sent_header H env = ok rs := by
      by_cases hd0 : env.destination = 0#u128
      · exact ⟨.Err .Destination, by unfold ndp.sent_header; simp [hd0]⟩
      · by_cases hd1 : env.destination = 1#u128
        · exact ⟨.Err .Destination, by unfold ndp.sent_header; simp [hd1]⟩
        · by_cases hs1 : env.source = 1#u128
          · exact ⟨.Err .Source, by unfold ndp.sent_header; simp [hd0, hd1, hs1]⟩
          · cases H with
            | NeighborSolicitation target =>
              by_cases ht0 : target = 0#u128
              · subst ht0; exact ⟨.Err .Target, (LinkNdSender.sent_header_ns_refuses env hd0 hd1 hs1).1⟩
              · by_cases ht1 : target = 1#u128
                · subst ht1; exact ⟨.Err .Target, (LinkNdSender.sent_header_ns_refuses env hd0 hd1 hs1).2⟩
                · exact ⟨.Ok (), LinkNdSender.sent_header_others _ env hd0 hd1 hs1
                    (fun _ _ _ _ _ _ h => by cases h) (fun h => ht0 (by injection h))
                    (fun h => ht1 (by injection h))⟩
            | RouterAdvertisement hop managed other lifetime reachable retrans =>
              unfold ndp.sent_header
              simp only [hd0, hd1, hs1, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
              split_ifs <;> exact ⟨_, rfl⟩
            | _ =>
              exact ⟨.Ok (), LinkNdSender.sent_header_others _ env hd0 hd1 hs1
                (fun _ _ _ _ _ _ h => by cases h) (by intro h; cases h) (by intro h; cases h)⟩
    cases rs with
    | Err e =>
      refine ⟨.Err e, ?_, fun _ s cause opts icmp _ => hsent_refutes e hs s cause opts icmp⟩
      unfold ndp.PutMessage.new
      rw [hv, bind_ok, Library.result_branch_ok, bind_ok]
      dsimp only
      rw [hs, bind_ok, Library.result_branch_err, bind_ok]
      dsimp only
      rw [Library.result_residual_same]
    | Ok u =>
      cases u
      -- Check the `env.source = 0 ∧ H = NS target` solicited-node check
      by_cases hns0 : ∃ target, H = .NeighborSolicitation target ∧ env.source = 0#u128 ∧
          env.destination ≠ (338963523518870617245727861372719464448#u128 ||| (target &&& 16777215#u128))
      · obtain ⟨target, rfl, h0, hne⟩ := hns0
        refine ⟨.Err .Destination, ?_, ?_⟩
        · unfold ndp.PutMessage.new
          rw [hv, bind_ok, Library.result_branch_ok, bind_ok, hs, bind_ok, Library.result_branch_ok,
            bind_ok]
          dsimp only
          rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]
          have hstep1 : lift (target &&& 16777215#u128) = ok (target &&& 16777215#u128) := rfl
          have hstep2 : lift (338963523518870617245727861372719464448#u128 ||| (target &&& 16777215#u128)) =
              ok (338963523518870617245727861372719464448#u128 ||| (target &&& 16777215#u128)) := rfl
          rw [hstep1, bind_ok, hstep2, bind_ok,
            ite_eq_left_of_eq_true _ _ (eq_true (bne_iff_ne.mpr hne))]
        · intro _ s cause opts icmp _ henc
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hspec⟩ := henc
          have hsrc_unspec : Link.Nd.isUnspecified ip.src = true := by
            rw [hsrc, h0, show (0#u128 : U128).val = 0 from rfl,
              LinkNdAddressFacts.unspecified 0 (by decide)]; rfl
          have hdst_sol : Link.Nd.isSolicitedNode ip.dst = true := (hspec.2.2.2.2.2.1 hsrc_unspec).2
          have hdst_eq : ip.dst = Link.Nd.solicitedNode (LinkNdEmitRfc.addr target) := by
            rcases hspec.2.1 with h | h
            · exact h
            · exfalso
              rw [h] at hdst_sol
              have hm := hspec.2.2.1
              have hpref := (LinkNdAddressFacts.solicitedNode_iff_prefix _).mp hdst_sol
              have hb0 : (LinkNdEmitRfc.addr target)[0] = 255 := by
                have := congrArg (fun l => l[0]?) hpref
                simp [LinkNdAddressFacts.solicitedPrefix] at this
                exact this
              simp [Link.Nd.isMulticast, hb0] at hm
          have haddr_eq : LinkNdEmitRfc.addr target = LinkWire.ip6 target.val := by
            simp [LinkNdEmitRfc.addr, LinkWire.ip6, Link.Nd.ip6At, Vector.ext_iff]
          rw [haddr_eq, ← solicitedNode_u128 target, hdst] at hdst_eq
          have hval_eq := (LinkWire.ip6_injective env.destination.hmax
            (338963523518870617245727861372719464448#u128 ||| (target &&& 16777215#u128)).hmax).mp hdst_eq
          exact hne (UScalar.eq_of_val_eq hval_eq)
      · have hsol_ok : ∀ target, H = .NeighborSolicitation target → env.source = 0#u128 →
            env.destination = (338963523518870617245727861372719464448#u128 ||| (target &&& 16777215#u128)) := by
          intro target hH h0
          by_contra hne
          exact hns0 ⟨target, hH, h0, hne⟩
        rw [hnew_body hv hs hsol_ok]
        obtain ⟨r, hr, hspec⟩ := putMessageBody_spec env H options ip hsrcB hpdstB
        refine ⟨r, hr, ?_⟩
        cases r with
        | Ok pm =>
          obtain ⟨hhop255, hfits, c, opts, hwrites, hopts, hcsum⟩ := hspec
          obtain ⟨hmap_opts, hok_opts, hslla_opts⟩ := (sendOpts_iff H env.source options.val opts).mp hopts
          have hreads := LinkNdEmitRfc.reads H c
          have hw_len : (LinkNdFixed.wireOf c H).length = (LinkNdEmitRfc.kindOf H).fixedLen := by
            rw [LinkNdFixed.wireOf_length, LinkNdEmitRfc.wireLen_val]
          have hbyte_lt : ∀ i, i < (LinkNdEmitRfc.kindOf H).fixedLen →
              Link.byteAt ((LinkNdFixed.wireOf c H ++ options.val).map Link.ofWire) i =
              Link.byteAt ((LinkNdFixed.wireOf c H).map Link.ofWire) i := fun i hi =>
            LinkNdEmitRfc.byteAt_append_left (LinkNdFixed.wireOf c H) options.val i (by omega)
          have hkind_min : 8 ≤ (LinkNdEmitRfc.kindOf H).fixedLen := by
            cases H <;> simp [LinkNdEmitRfc.kindOf, Link.Nd.Kind.fixedLen]
          have hfixed_map : ((LinkNdFixed.wireOf c H ++ options.val).map Link.ofWire).take (LinkNdEmitRfc.kindOf H).fixedLen =
              (LinkNdFixed.wireOf c H).map Link.ofWire := by
            rw [List.map_append, List.take_append_of_le_length (by simp [hw_len]),
              List.take_of_length_le (by simp [hw_len])]
          refine ⟨hhop255, hfits, hav, hs, ?_, c, opts, hwrites, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hok_opts, ?_⟩
          · intro target hH h0
            have heq := hsol_ok target hH h0
            have haddr_eq : LinkNdEmitRfc.addr target = LinkWire.ip6 target.val := by
              simp [LinkNdEmitRfc.addr, LinkWire.ip6, Link.Nd.ip6At, Vector.ext_iff]
            rw [hdst, heq, haddr_eq, solicitedNode_u128]
          · simp [hw_len]
          · rw [hbyte_lt 0 (by omega)]
            have hk := hreads.kind
            cases H <;> simp [LinkNdEmitRfc.kindOf, Link.Nd.kindOf, Link.Nd.Kind.type] at hk ⊢ <;>
              (split at hk <;> simp_all)
          · rw [hbyte_lt 1 (by omega)]; exact hreads.code
          · -- `bodyOf` depends only on the first `fixedLen` bytes
            have hbo := hreads.body
            cases H with
            | RouterSolicitation => exact hbo
            | RouterAdvertisement hop managed other lifetime reachable retrans =>
              simp only [LinkNdEmitRfc.kindOf, Link.Nd.bodyOf, Link.be16At, Link.be32At] at hbo ⊢
              have hb16 : ∀ j, j < 16 →
                  Link.byteAt ((LinkNdFixed.wireOf c (.RouterAdvertisement hop managed other lifetime reachable retrans) ++ options.val).map Link.ofWire) j =
                  Link.byteAt ((LinkNdFixed.wireOf c (.RouterAdvertisement hop managed other lifetime reachable retrans)).map Link.ofWire) j := fun j hj =>
                hbyte_lt j (by simp [LinkNdEmitRfc.kindOf, Link.Nd.Kind.fixedLen]; exact hj)
              simp only [hb16 4 (by omega), hb16 5 (by omega), hb16 6 (by omega),
                hb16 7 (by omega), hb16 8 (by omega), hb16 9 (by omega),
                hb16 10 (by omega), hb16 11 (by omega), hb16 12 (by omega),
                hb16 13 (by omega), hb16 14 (by omega), hb16 15 (by omega)]
              exact hbo
            | NeighborSolicitation target =>
              simp only [LinkNdEmitRfc.kindOf, Link.Nd.bodyOf] at hbo ⊢
              have hip_eq : Link.Nd.ip6At ((LinkNdFixed.wireOf c (.NeighborSolicitation target) ++ options.val).map Link.ofWire) 8 =
                  Link.Nd.ip6At ((LinkNdFixed.wireOf c (.NeighborSolicitation target)).map Link.ofWire) 8 := by
                ext j hj; simp only [Link.Nd.ip6At, Vector.getElem_ofFn, List.map_append,
                  List.getD_eq_getElem?_getD]
                rw [List.getElem?_append_left (by simp [hw_len, LinkNdEmitRfc.kindOf, Link.Nd.Kind.fixedLen]; omega)]
              rw [hip_eq]; exact hbo
            | NeighborAdvertisement router solicited overrides target =>
              simp only [LinkNdEmitRfc.kindOf, Link.Nd.bodyOf] at hbo ⊢
              have hip_eq : Link.Nd.ip6At ((LinkNdFixed.wireOf c (.NeighborAdvertisement router solicited overrides target) ++ options.val).map Link.ofWire) 8 =
                  Link.Nd.ip6At ((LinkNdFixed.wireOf c (.NeighborAdvertisement router solicited overrides target)).map Link.ofWire) 8 := by
                ext j hj; simp only [Link.Nd.ip6At, Vector.getElem_ofFn, List.map_append,
                  List.getD_eq_getElem?_getD]
                rw [List.getElem?_append_left (by simp [hw_len, LinkNdEmitRfc.kindOf, Link.Nd.Kind.fixedLen]; omega)]
              rw [hbyte_lt 4 (by omega), hip_eq]; exact hbo
            | Redirect target dest =>
              simp only [LinkNdEmitRfc.kindOf, Link.Nd.bodyOf] at hbo ⊢
              have hip1 : Link.Nd.ip6At ((LinkNdFixed.wireOf c (.Redirect target dest) ++ options.val).map Link.ofWire) 8 =
                  Link.Nd.ip6At ((LinkNdFixed.wireOf c (.Redirect target dest)).map Link.ofWire) 8 := by
                ext j hj; simp only [Link.Nd.ip6At, Vector.getElem_ofFn, List.map_append,
                  List.getD_eq_getElem?_getD]
                rw [List.getElem?_append_left (by simp [hw_len, LinkNdEmitRfc.kindOf, Link.Nd.Kind.fixedLen]; omega)]
              have hip2 : Link.Nd.ip6At ((LinkNdFixed.wireOf c (.Redirect target dest) ++ options.val).map Link.ofWire) 24 =
                  Link.Nd.ip6At ((LinkNdFixed.wireOf c (.Redirect target dest)).map Link.ofWire) 24 := by
                ext j hj; simp only [Link.Nd.ip6At, Vector.getElem_ofFn, List.map_append,
                  List.getD_eq_getElem?_getD]
                rw [List.getElem?_append_left (by simp [hw_len, LinkNdEmitRfc.kindOf, Link.Nd.Kind.fixedLen]; omega)]
              rw [hip1, hip2]; exact hbo
          · rw [List.map_append, List.drop_append,
              List.drop_eq_nil_of_le (by simp [hw_len]), List.nil_append,
              show (LinkNdEmitRfc.kindOf H).fixedLen - ((LinkNdFixed.wireOf c H).map Link.ofWire).length = 0 by simp [hw_len],
              List.drop_zero, hmap_opts]
          · have hres := hreads.reserved
            cases H with
            | RouterSolicitation => intro i h4 h8; rw [hbyte_lt i (by simp [LinkNdEmitRfc.kindOf, Link.Nd.Kind.fixedLen]; omega)]; exact hres i h4 h8
            | RouterAdvertisement _ _ _ _ _ _ => show Link.byteAt _ 5 % 64 = 0; rw [hbyte_lt 5 (by omega)]; exact hres
            | NeighborSolicitation _ => intro i h4 h8; rw [hbyte_lt i (by simp [LinkNdEmitRfc.kindOf, Link.Nd.Kind.fixedLen]; omega)]; exact hres i h4 h8
            | NeighborAdvertisement _ _ _ _ =>
              refine ⟨by rw [hbyte_lt 4 (by omega)]; exact hres.1,
                fun i h5 h8 => by rw [hbyte_lt i (by simp [LinkNdEmitRfc.kindOf, Link.Nd.Kind.fixedLen]; omega)]; exact hres.2 i h5 h8⟩
            | Redirect _ _ => intro i h4 h8; rw [hbyte_lt i (by simp [LinkNdEmitRfc.kindOf, Link.Nd.Kind.fixedLen]; omega)]; exact hres i h4 h8
          · rw [← hcsum]; unfold Link.be16At
            rw [hbyte_lt 2 (by omega), hbyte_lt 3 (by omega)]; exact hreads.checksum
          · intro hunspec hsol
            have h0 : env.source = 0#u128 := by
              rw [hsrc, LinkNdAddressFacts.unspecified _ env.source.hmax] at hunspec
              exact UScalar.eq_of_val_eq (by simpa using hunspec)
            exact hslla_opts h0 hsol
        | Err e =>
          intro hle s cause opts icmp hdrop_opts henc
          obtain ⟨_, _, _, _, _, hopts_drop, _, _, hopts_ok, hhop_enc, _, _, _, _, hbody_enc⟩ := henc
          rw [hkind_body] at hopts_drop
          rcases hspec with hhop_ne | hgt | hsend_none
          · apply hhop_ne; apply UScalar.eq_of_val_eq
            show env.hop_limit.val = 255; omega
          · omega
          · have hso : sendOpts H env.source options.val = some opts :=
              (sendOpts_iff H env.source options.val opts).mpr ⟨by rw [← hdrop_opts, hopts_drop],
                fun o ho => (hopts_ok o ho).1, fun h0 hsol => by
                  have hunspec : Link.Nd.isUnspecified ip.src = true := by
                    rw [hsrc, h0, show (0#u128 : U128).val = 0 from rfl,
                      LinkNdAddressFacts.unspecified 0 (by decide)]; rfl
                  cases H with
                  | RouterSolicitation => exact hbody_enc.2.1 hunspec
                  | NeighborSolicitation target => exact (hbody_enc.2.2.2.2.2.1 hunspec).1
                  | _ => simp [LinkNdOptionRead.solicits] at hsol⟩
            rw [hsend_none] at hso; simp at hso

#print axioms put_message_refines

end LinkNdEncode
