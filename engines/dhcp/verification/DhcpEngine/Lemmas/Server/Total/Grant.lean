import DhcpEngine.Lemmas.Server.Encode.Ok
import DhcpEngine.Lemmas.Server.Grant.Options
import DhcpEngine.Lemmas.Server.Grant.Max
import DhcpEncodeTotal
import DhcpEngine.Lemmas.Server.PoolsD
import DhcpEngine.Effect.Server.Budget.ReplyBytesMax
import DhcpEngine.Effect.Server.Top.ParamsMax
import DhcpEngine.Effect.Server.Top.ParamBytesMax
import DhcpEngine.Effect.Server.Top.ParamsEmpty

/-! # Building a reply never panics

The per-function existence lemmas of the reply path: `recorded_total`,
`encode_total` (through the codec's `order_reply_options_total` and
`encode_message_total`), `destination_total`, and from them `grant_total`
(a DHCPOFFER or a DHCPACK of a DHCPREQUEST), `nak_total` and
`parameters_only_total` (a DHCPACK to a DHCPINFORM). Each returns, with or
without a reply, from the premises every call of the server gives it. -/

set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerStep DhcpServerDraft DhcpServerChoice DhcpServerReplyCfg
  DhcpServerTimerPick DhcpServerTimes DhcpServerEncode DhcpServerEncodeOk

/-- Closes a goal `∃ x, f = ok x` whose program is only branches over
values ending in `ok`. -/
syntax "ok_tac" : tactic
macro_rules
  | `(tactic| ok_tac) =>
    `(tactic| first
      | exact ⟨_, rfl⟩
      | (simp only [bind_ok]; ok_tac)
      | (split <;> ok_tac))

namespace DhcpServerTotalGrant

variable {M B O D J : Type}

theorem nge {ty : UScalarTy} {a b : UScalar ty} (h : ¬ a ≥ b) : a.val < b.val := by
  have : ¬ b.val ≤ a.val := fun h' => h ((UScalar.le_equiv _ _).2 h')
  omega

theorem nlt {ty : UScalarTy} {a b : UScalar ty} (h : ¬ a < b) : b.val ≤ a.val := by
  have : ¬ a.val < b.val := fun h' => h ((UScalar.lt_equiv _ _).2 h')
  omega

/-! ## `recorded` -/

theorem recorded_loop_total (d : server.select.Draft) (hd : DraftOk d) :
    ∀ (n : Nat) (P : server.Params) (used i : Usize), d.count.val - i.val = n →
      i.val ≤ d.count.val → P.count.val ≤ 154 → used.val ≤ 308 →
      ∃ r, server.receive.recorded_loop d P used i = ok r := by
  have hcnt := hd.count
  have hel := entries_length d
  have hvl := values_length d
  have hU := DhcpEncode.usize_max_ge_2_32
  have hdr := hd.room
  intro n
  induction n with
  | zero =>
    intro P used i hn hi hP hu
    rw [server.receive.recorded_loop]
    have hnlt : ¬ (i < d.count) := fun h => by have := (UScalar.lt_equiv _ _).1 h; omega
    simp only [hnlt, ↓reduceIte]
    exact ⟨_, rfl⟩
  | succ k ih =>
    intro P used i hn hi hP hu
    rw [server.receive.recorded_loop]
    have hlt : i < d.count := (UScalar.lt_equiv _ _).2 (by omega)
    have hie : i.val < d.entries.val.length := by omega
    simp only [hlt, ↓reduceIte, DhcpEncode.array_idx d.entries i (by simp; omega), bind_ok]
    set e := d.entries.val[i.val]'hie
    have hmem : e ∈ d.entries.val.take d.count.val :=
      List.mem_iff_getElem.2 ⟨i.val, by simp; omega, by simp [e]⟩
    have hb := hd.bounds e hmem
    obtain ⟨i7, hi7, hi7v⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
      (by simp; omega))
    have hi7' : i7.val = i.val + 1 := by rw [hi7v]; simp
    rw [DhcpServerRecorded.config_param_spec, bind_ok]
    split
    · split
      · exact ⟨_, rfl⟩
      rename_i hfull
      have hPc : P.count.val < 154 := by
        have := nge hfull; simpa [DhcpServerEffect.PARAMS_MAX_eq] using this
      obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.sub_spec (x := server.PARAM_BYTES_MAX)
        (y := used) (by simp [DhcpServerEffect.PARAM_BYTES_MAX_eq]; omega))
      have hi1' : i1.val = 308 - used.val := by simp [DhcpServerEffect.PARAM_BYTES_MAX_eq] at hi1v; omega
      rw [hi1, bind_ok]
      split
      · exact ⟨_, rfl⟩
      rename_i hroom
      have hroom' : e.len.val ≤ i1.val := nlt hroom
      obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec (Usize.add_spec (x := used) (y := e.len)
        (by omega))
      rw [hi2, bind_ok]
      obtain ⟨⟨s, back⟩, hs, hsv⟩ := Library.ok_of_spec
        (Array.index_mut_SliceIndexRangeUsizeSlice.step P.octets
          { start := used, «end» := i2 }
          (by change used.val ≤ i2.val; omega) (by change i2.val ≤ (308#usize).val; simp; omega))
      obtain ⟨hsval, -, -⟩ := hsv
      dsimp only at hsval
      rw [hs, DhcpServerDraft.bind_ok₂]
      obtain ⟨i3, hi3, hi3v⟩ := Library.ok_of_spec (Usize.add_spec (x := e.start) (y := e.len)
        (by omega))
      rw [hi3, bind_ok]
      obtain ⟨s1, hs1, hs1v⟩ := Library.ok_of_spec
        (Array.index_SliceIndexRangeUsizeSlice.step d.values { start := e.start, «end» := i3 }
          (by change e.start.val ≤ i3.val; omega)
          (by change i3.val ≤ (548#usize).val; simp; omega))
      rw [hs1, bind_ok]
      have hs1l : s1.val.length = e.len.val := by
        rw [hs1v.1]; dsimp only; rw [hi3v]
        simp only [List.slice, List.length_take, List.length_drop]
        omega
      have hpl : P.octets.val.length = 308 := by simp
      have hcopy : core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1 = ok s1 :=
        DhcpEncode.copy_from_slice_ok s s1 (by
          rw [hsval, hs1l, List.slice, List.length_take, List.length_drop, hpl]
          omega)
      rw [hcopy, bind_ok]
      try simp only [lift, bind_ok]
      -- the entry the code records
      generalize hU : Array.update P.entries P.count _ = U
      obtain ⟨st, hU⟩ : ∃ st : server.Stored, Array.update P.entries P.count st = U := ⟨_, hU⟩
      subst hU
      obtain ⟨a, ha, -⟩ := DhcpEncode.array_update_ok P.entries P.count st
        (by change P.count.val < (154#usize).val; simp; omega)
      rw [ha, bind_ok]
      obtain ⟨i6, hi6, hi6v⟩ := Library.ok_of_spec (Usize.add_spec (x := P.count) (y := 1#usize)
        (by simp; omega))
      rw [hi6, bind_ok, hi7, bind_ok]
      exact ih _ i2 i7 (by omega) (by omega) (by simp at hi6v ⊢; omega) (by omega)
    · rw [hi7, bind_ok]
      exact ih P used i7 (by omega) (by omega) hP hu

theorem recorded_total (d : server.select.Draft) (hd : DraftOk d) :
    ∃ r, server.receive.recorded d = ok r :=
  recorded_loop_total d hd _ _ 0#usize 0#usize rfl (by simp) (by simp [DhcpServerEffect.Params_EMPTY_count])
    (by simp)

/-! ## `encode` -/

theorem encode_total (c : server.config.Config) (r : server.request.Request) (j : Slice U8)
    (answer : server.reply.Answer) (fx : dhcp.Fixed) (d : server.select.Draft) (out : Slice U8)
    (hd : DraftOk d) (hout : 548 ≤ out.val.length)
    (hprl : r.prl.start.val + r.prl.length.val ≤ j.val.length)
    (hov : fx.overload = .None) :
    ∃ x, server.reply.encode c r j answer fx d out = ok x := by
  have hR : server.budget.REPLY_BYTES_MAX.val = 548 := DhcpServerEffect.REPLY_BYTES_MAX_val
  have hcnt := hd.count
  have hroom := hd.room
  have hel := entries_length d
  have hvl := values_length d
  unfold server.reply.encode
  obtain ⟨ps, hps, -⟩ := value_spec r.prl j hprl
  rw [hps, bind_ok]
  obtain ⟨⟨s1, back⟩, hs1, hs1v⟩ := Library.ok_of_spec
    (Array.index_mut_SliceIndexRangeToUsizeSlice d.entries { «end» := d.count }
      (by change d.count.val ≤ (160#usize).val; simp; omega))
  obtain ⟨-, -, hback⟩ := hs1v
  rw [hs1, bind_ok₂]
  obtain ⟨s2, hs2, -⟩ := DhcpEncodeTotal.order_reply_options_total ps s1
  rw [hs2, bind_ok]
  have hbackv : (back s2).val = d.entries.val.setSlice! 0 s2.val := hback s2
  simp only [Array.index_SliceIndexRangeToUsizeSlice]
  obtain ⟨e', he', -⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := d.count }
      (back s2).to_slice (by
        change d.count.val ≤ (back s2).to_slice.val.length
        simp [Array.to_slice, hbackv]; omega))
  rw [he', bind_ok]
  obtain ⟨v', hv', hv'v⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := d.used }
      d.values.to_slice (by change d.used.val ≤ d.values.to_slice.val.length; simp; omega))
  rw [hv', bind_ok]
  have hv'l : v'.val.length ≤ 548 := by
    rw [hv'v.1]; simp [Array.to_slice, List.slice]
  simp only [Slice.index_mut_SliceIndexRangeToUsizeSliceInst]
  obtain ⟨⟨w, back1⟩, hw, hwv⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
      { «end» := server.budget.REPLY_BYTES_MAX } out
      (by change server.budget.REPLY_BYTES_MAX.val ≤ out.val.length; omega))
  obtain ⟨hwval, -, -⟩ := hwv
  rw [hw, bind_ok₂]
  have hwl : w.val.length = 548 := by
    rw [hwval]; simp [List.slice, hR]; omega
  cases answer <;>
  · simp only [lift, bind_ok, ↓reduceIte, Bool.false_eq_true]
    first
    | (obtain ⟨⟨res, w2⟩, henc⟩ := DhcpEncodeTotal.encode_message_total fx
          (Array.to_slice (Std.Array.empty U8)) (Array.to_slice (Std.Array.empty U8)) e' v' w hov
          (by omega) (by omega)
       rw [henc, bind_ok₂, bind_ok₂]
       cases res <;> exact ⟨_, rfl⟩)
    | (obtain ⟨⟨res, w2⟩, henc⟩ := DhcpEncodeTotal.encode_message_total fx c.server_name
          c.boot_file e' v' w hov (by omega) (by omega)
       rw [henc, bind_ok₂, bind_ok₂]
       cases res <;> exact ⟨_, rfl⟩)

/-! ## `destination` -/

theorem destination_total (c : server.config.Config) (r : server.request.Request)
    (answer : server.reply.Answer) (y own : U32) (hl : r.header.hlen.val ≤ 16) :
    ∃ dst, server.reply.destination c r answer y own = ok dst := by
  open DhcpServerRoute in
  have key : ∀ a : server.reply.Answer, (a = .Offer ∨ a = .Ack) →
      ∃ dst, server.reply.destination c r a y own = ok dst := by
    intro a hans
    have hni : a ≠ .Inform := by rcases hans with rfl | rfl <;> simp
    by_cases h1 : r.header.giaddr = 0#u32
    swap
    · exact ⟨_, destination_relay c r a y own hni h1⟩
    by_cases h2 : r.header.ciaddr = 0#u32
    swap
    · exact ⟨_, (destination_ciaddr c r a y own hans h1 h2).trans (to_client_eq _ _)⟩
    have hbe := DhcpServerReply.broadcast_eq r
    cases hd : decide (r.header.flags ≥ 32768#u16)
    · rw [hd] at hbe
      by_cases h6 : r.header.hlen = 6#u8
      swap
      · exact ⟨_, (destination_hlen c r a y own hans h1 h2 hbe h6).trans (broadcast_eq _)⟩
      cases hu : c.unicast with
      | Possible =>
        obtain ⟨d, ha, -⟩ := to_hardware_eq own r y hl
        exact ⟨_, (destination_unicast c r a y own hans h1 h2 hbe h6 hu).trans ha⟩
      | Impossible =>
        exact ⟨_, (destination_no_unicast c r a y own hans h1 h2 hbe h6 hu).trans (broadcast_eq _)⟩
    · rw [hd] at hbe
      exact ⟨_, (destination_flag c r a y own hans h1 h2 hbe).trans (broadcast_eq _)⟩
  cases answer with
  | Offer => exact key _ (Or.inl rfl)
  | Ack => exact key _ (Or.inr rfl)
  | Inform =>
    exact ⟨_, (DhcpServerRoute.destination_inform c r y own).trans (DhcpServerRoute.to_client_eq _ _)⟩
  | Nak =>
    by_cases hg : r.header.giaddr = 0#u32
    · exact ⟨_, (DhcpServerRoute.destination_nak c r y own hg).trans (DhcpServerRoute.broadcast_eq _)⟩
    · exact ⟨_, DhcpServerRoute.destination_relay c r .Nak y own (by simp) hg⟩

/-! ## Replies -/

/-- What every reply of a call is built from: a sound configuration, the
client's pool row, the request the spec reads as `m`, the client's key and
request list as the spec's, a reply buffer of 548 octets or more. -/
structure Prem (c : server.config.Config) (p : Usize) (k : server.Key)
    (r : server.request.Request) (j : Slice U8) (m : Dhcp.Message) (out : Slice U8) : Prop where
  sound : server.config.sound c = ok true
  pool : p.val < c.pools.val.length
  req : ReqOf r m j.val
  key : keyOf k = m.key
  keyLen : k.length.val ≤ 255
  requests : ∀ code, server.request.Request.requests r j code = ok (m.requests (oct code))
  room : 548 ≤ out.val.length

/-- The premises over the fields of a context the code built. -/
theorem Prem.of_ctx {c p k r j m out} (h : Prem c p k r j m out) {ctx prm}
    (hx : CtxIs ctx c p k r j prm) :
    Prem ctx.config ctx.pool ctx.key ctx.request ctx.joined m out := by
  cases hx
  subst_vars
  exact h

/-- A selection for the parameters `prm` of a binding. -/
theorem sel_of {c p k r j m out} (h : Prem c p k r j m out) (prm : server.Params)
    (hcount : prm.count.val ≤ 154)
    (hstored : ∀ e ∈ prm.entries.val.take prm.count.val, e.start.val + e.length.val ≤ 308) :
    Sel c p k r j prm m (ip (c.pools.val[p.val]'h.pool).network)
      (some { addr := 0, expiry := none, t1 := none, t2 := none, params := paramsOf prm,
              released := false }) where
  cfg := cfg_of_sound c h.sound
  pool := h.pool
  net := DhcpServerPoolsD.subnetOf_of_on h.sound p.val h.pool _
    ((DhcpServerSound.sound_pools c h.sound).1 p.val h.pool).network
  key := h.key
  keyLen := h.keyLen
  req := h.req
  requests := h.requests
  bind := fun _ => rfl
  count := hcount
  stored := hstored

theorem grant_total {ctx m out}
    (h : Prem ctx.config ctx.pool ctx.key ctx.request ctx.joined m out)
    (hcount : ctx.binding.count.val ≤ 154)
    (hstored : ∀ e ∈ ctx.binding.entries.val.take ctx.binding.count.val, e.start.val + e.length.val ≤ 308)
    (answer : server.reply.Answer) (address : U32) (lease : Duration)
    (hl0 : lease ≠ .Seconds 0#u32) :
    ∃ x, server.receive.grant ctx answer address lease out = ok x := by
  have hsel := sel_of h ctx.binding hcount hstored
  have hpool := h.pool
  have hpo := (DhcpServerSound.sound_pools ctx.config h.sound).1 ctx.pool.val hpool
  have hp1 : DhcpServerComputed.WireOpt (ctx.config.pools.val[ctx.pool.val]'hpool).renewal_time := by
    intro d hd
    cases d with
    | Seconds n => exact hpo.renewal n hd
    | Infinity => trivial
  have hp2 : DhcpServerComputed.WireOpt (ctx.config.pools.val[ctx.pool.val]'hpool).rebinding_time := by
    intro d hd
    cases d with
    | Seconds n => exact hpo.rebinding n hd
    | Infinity => trivial
  unfold server.receive.grant
  obtain ⟨d0, hd0, hok0, -⟩ := new_spec
  rw [hd0, bind_ok]
  generalize hG : server.receive.grant_options d0 ctx answer _ = G
  obtain ⟨gr, hG, hgl⟩ : ∃ gr : server.receive.Grant,
      server.receive.grant_options d0 ctx answer gr = G ∧ gr.lease = lease := ⟨_, hG, rfl⟩
  subst hG
  obtain ⟨bg, d4, hgo, ⟨hd4, -⟩⟩ := DhcpServerGrantItems.grant_options_spec hsel d0 hok0 answer
    gr (by rw [hgl]; exact hl0) hp1 hp2
  rw [bind_pair _ bg d4 _ hgo]
  cases bg
  · exact ⟨_, rfl⟩
  simp only [↓reduceIte]
  obtain ⟨P0, hP0⟩ := recorded_total d4 hd4
  rw [hP0, bind_ok]
  cases P0 with
  | none => exact ⟨_, rfl⟩
  | some P =>
  try dsimp only
  obtain ⟨fx, hfx, hfxs⟩ := fixed_spec ctx.config ctx.request answer address
  rw [hfx, bind_ok]
  obtain ⟨⟨o1, d5, out1⟩, henc⟩ := encode_total ctx.config ctx.request ctx.joined answer fx d4 out hd4 h.room h.req.prlIn hfxs.overload
  simp only [henc, bind_ok, uncurry_apply_pair]
  cases o1 with
  | none => exact ⟨_, rfl⟩
  | some n =>
    simp only [DhcpEncode.slice_idx _ _ hpool, bind_ok]
    obtain ⟨dst, hdst⟩ := destination_total ctx.config ctx.request answer address (ctx.config.pools.val[ctx.pool.val]'hpool).server_address h.req.hlenLe
    simp only [hdst, bind_ok]
    exact ⟨_, rfl⟩

theorem nak_total (inst : server.Memory M B O D J) (s : server.Server M B O D J)
    {p k r j m out} (h : Prem s.config p k r j m out)
    (hj : inst.coreconvertAsRefSelf_JoinedSliceU8Inst.as_ref s.arenas.joined = ok j) :
    ∃ x, server.acknowledge.Server.nak inst s r p out = ok x := by
  unfold server.acknowledge.Server.nak
  rw [DhcpEncode.slice_idx _ _ h.pool, bind_ok]
  obtain ⟨d0, hd0, hok0, -⟩ := new_spec
  rw [hd0, bind_ok]
  obtain ⟨b, d1, hc, ⟨hd1, -⟩⟩ := controls_spec d0 .Nak _ hok0
  rw [bind_pair _ b d1 _ hc]
  cases b
  · exact ⟨_, rfl⟩
  simp only [↓reduceIte]
  rw [hj, bind_ok]
  obtain ⟨b2, d2, hcl, ⟨hd2, -⟩⟩ := closing_spec d1 r j .Nak hd1 h.req.clientIdIn
  rw [bind_pair _ b2 d2 _ hcl]
  cases b2
  · exact ⟨_, rfl⟩
  simp only [↓reduceIte]
  obtain ⟨fx, hfx, hfxs⟩ := fixed_spec s.config r .Nak 0#u32
  rw [hfx, bind_ok]
  obtain ⟨⟨o1, d5, out1⟩, henc⟩ := encode_total s.config r j .Nak fx d2 out hd2 h.room
    h.req.prlIn hfxs.overload
  simp only [henc, bind_ok, uncurry_apply_pair]
  cases o1 with
  | none => exact ⟨_, rfl⟩
  | some n =>
    obtain ⟨dst, hdst⟩ := destination_total s.config r .Nak 0#u32 (s.config.pools.val[p.val]'h.pool).server_address h.req.hlenLe
    simp only [hdst, bind_ok]
    exact ⟨_, rfl⟩

theorem parameters_only_total {c p k r j m out} (h : Prem c p k r j m out) :
    ∃ x, server.receive.parameters_only c r j p k server.Params.EMPTY out = ok x := by
  have hsel := sel_of h server.Params.EMPTY (by simp [DhcpServerEffect.Params_EMPTY_count])
    (by simp [DhcpServerEffect.Params_EMPTY_count])
  unfold server.receive.parameters_only
  rw [DhcpEncode.slice_idx _ _ h.pool, bind_ok]
  obtain ⟨d0, hd0, hok0, -⟩ := new_spec
  rw [hd0, bind_ok]
  obtain ⟨b, d1, hc, ⟨hd1, -⟩⟩ := controls_spec d0 .Inform _ hok0
  rw [bind_pair _ b d1 _ hc]
  cases b
  · exact ⟨_, rfl⟩
  simp only [↓reduceIte]
  obtain ⟨b2, d2, hcl, ⟨hd2, -⟩⟩ := closing_spec d1 r j .Inform hd1 h.req.clientIdIn
  rw [bind_pair _ b2 d2 _ hcl]
  cases b2
  · exact ⟨_, rfl⟩
  simp only [↓reduceIte]
  -- the selection context the code builds
  generalize hP : server.select.parameters d2 _ = P
  obtain ⟨ctx, hP, hcx⟩ : ∃ ctx : server.select.Context,
      server.select.parameters d2 ctx = P ∧ CtxIs ctx c p k r j server.Params.EMPTY :=
    ⟨_, hP, CtxIs.self _⟩
  subst hP
  obtain ⟨b3, d3, hpa, ⟨hd3, -⟩⟩ := DhcpServerParams.parameters_spec (hcx.sel hsel) d2 hd2
  rw [bind_pair _ b3 d3 _ hpa]
  cases b3
  · exact ⟨_, rfl⟩
  simp only [↓reduceIte]
  obtain ⟨fx, hfx, hfxs⟩ := fixed_spec c r .Inform 0#u32
  rw [hfx, bind_ok]
  obtain ⟨⟨o1, d5, out1⟩, henc⟩ := encode_total c r j .Inform fx d3 out hd3 h.room
    h.req.prlIn hfxs.overload
  simp only [henc, bind_ok, uncurry_apply_pair]
  cases o1 with
  | none => exact ⟨_, rfl⟩
  | some n =>
    obtain ⟨dst, hdst⟩ := destination_total c r .Inform 0#u32 (c.pools.val[p.val]'h.pool).server_address h.req.hlenLe
    simp only [hdst, bind_ok]
    exact ⟨_, rfl⟩

end DhcpServerTotalGrant
