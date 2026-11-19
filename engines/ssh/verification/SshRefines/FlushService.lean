import SshRefines.SentChannel

/-! # The service queue's flush (RFC 4253 sections 6.1, 7.1, 7.3; RFC 4254)

`sent_service_spec`: the effects of sending any message the service queue
holds are the spec's (`SshSpec.sentEffects`). The room and machine limits
each arm needs are asked only for the messages that use them. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open RingProofs View

variable {B N M A W : Type}

theorem globalReq_clone {bi : world.Bytes B} {wi : world.World W B N M} {ai : world.Accounts A B}
    {m : Model B N M A} {c : SshSpec.Config} {w : W} (laws : Laws bi wi ai m c w)
    (q : types.GlobalReq B) :
    types.GlobalReq.Insts.CoreCloneClone.clone bi.corecloneCloneInst q = ok q := by
  have cl := laws.cloneBytes
  cases q <;> simp [types.GlobalReq.Insts.CoreCloneClone.clone, cl,
    core.clone.impls.CloneU32.clone, lift]

theorem chanReq_clone {bi : world.Bytes B} {wi : world.World W B N M} {ai : world.Accounts A B}
    {m : Model B N M A} {c : SshSpec.Config} {w : W} (laws : Laws bi wi ai m c w)
    (q : types.ChanReq B) :
    types.ChanReq.Insts.CoreCloneClone.clone bi.corecloneCloneInst q = ok q := by
  have cl := laws.cloneBytes
  cases q <;> simp [types.ChanReq.Insts.CoreCloneClone.clone, cl,
    core.clone.impls.CloneU32.clone, core.clone.impls.CloneBool.clone, lift]

/-- RFC 4252, RFC 4254: the effects of sending any message that is not a key
exchange packet are the spec's (`SshSpec.sentEffects`). -/
theorem sent_service_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (laws : Laws bi wi ai m c s.world)
    (ag : Agrees s.settings c)
    (x : types.Msg B N) (kind : SshSpec.Memory.nonKex (msg m x) = true)
    (fitsOutput : (ringList s.output).length + 1 < s.output.slots.val.length)
    (fitsNotices : (ringList s.notices).length < s.notices.slots.val.length)
    (count : ∀ names, msg m x = .userauthFailure names false → FailureFits (view m c s))
    (globalRoom : ∀ request, x = .GlobalRequest true request →
      (ringList s.global_out).length < s.global_out.slots.val.length)
    (remote : ∀ reply request, x = .GlobalRequest reply request → IsTcpipForward request →
      RemoteFits (view m c s))
    (requests : ∀ peer request, x = .ChannelRequest peer true request →
      RequestsOutFits (view m c s) (u32 peer)) :
    ∃ sent s', engine.sent_of bi.corecloneCloneInst x = ok sent ∧
      engine.Ssh.sent_effects bi wi ai s sent = ok s' ∧ Wf s' ∧ Keeps s s' ∧
      view m c s' = SshSpec.sentEffects c (view m c s) (msg m x) := by
  have nothing : ∀ sent, sent = engine.Sent.Nothing →
      (∀ a : SshSpec.State, SshSpec.sentEffects c a (msg m x) = a) →
      engine.sent_of bi.corecloneCloneInst x = ok sent →
      ∃ sent s', engine.sent_of bi.corecloneCloneInst x = ok sent ∧
        engine.Ssh.sent_effects bi wi ai s sent = ok s' ∧ Wf s' ∧ Keeps s s' ∧
        view m c s' = SshSpec.sentEffects c (view m c s) (msg m x) := by
    intro sent e same h
    subst e
    exact ⟨_, s, h, sent_nothing_spec bi wi ai s, wf, Keeps.refl s, (same _).symm⟩
  cases x <;> simp [msg, SshSpec.Memory.nonKex, SshSpec.Memory.isKex,
    SshSpec.Memory.isKexinit, SshSpec.Memory.isReply, SshSpec.Memory.isNewkeys] at kind
  case Disconnect reason desc lang =>
    obtain ⟨s', h, w', k', v⟩ := sent_disconnect_spec bi wi ai m c s wf (by omega) fitsNotices
      reason (m.bytes desc) (m.bytes lang)
    exact ⟨_, s', by simp [engine.sent_of], h, w', k', v⟩
  case UserauthFailure names partialSuccess =>
    obtain ⟨s', h, w', k', v⟩ := sent_failure_spec bi wi ai m c s wf laws ag fitsOutput
      fitsNotices (names.val.map m.bytes) partialSuccess
      (fun e => count (names.val.map m.bytes) (by simp [msg, e]))
    exact ⟨_, s', by simp [engine.sent_of], h, w', k', v⟩
  case UserauthFailureMethods ms partialSuccess =>
    obtain ⟨s', h, w', k', v⟩ := sent_failure_spec bi wi ai m c s wf laws ag fitsOutput
      fitsNotices (methods ms) partialSuccess
      (fun e => count (methods ms) (by simp [msg, e]))
    exact ⟨_, s', by simp [engine.sent_of], h, w', k', v⟩
  case UserauthSuccess =>
    obtain ⟨s', h, w', k', v⟩ := sent_success_spec bi wi ai m c s wf laws fitsNotices
    exact ⟨_, s', by simp [engine.sent_of], h, w', k', v⟩
  case UserauthPkOk alg blob =>
    obtain ⟨s', h, w', k', v⟩ := sent_pause_spec bi wi ai m c s wf
      (.userauthPkOk (m.bytes alg) (m.bytes blob)) (Or.inl ⟨_, _, rfl⟩)
    exact ⟨_, s', by simp [engine.sent_of], h, w', k', v⟩
  case UserauthPasswdChangereq prompt lang =>
    obtain ⟨s', h, w', k', v⟩ := sent_pause_spec bi wi ai m c s wf
      (.userauthPasswdChangereq (m.bytes prompt) (m.bytes lang)) (Or.inr ⟨_, _, rfl⟩)
    exact ⟨_, s', by simp [engine.sent_of], h, w', k', v⟩
  case GlobalRequest reply request =>
    obtain ⟨s', h, w', k', v⟩ := sent_global_spec bi wi ai m c s wf laws reply request
      (fun e => globalRoom request (by rw [e])) (remote reply request rfl)
    exact ⟨_, s', by simp [engine.sent_of, globalReq_clone laws], h, w', k', v⟩
  case ChannelRequest peer reply request =>
    obtain ⟨s', h, w', k', v⟩ := sent_request_spec bi wi ai m c s wf peer reply request
      (fun e => requests peer request (by rw [e]))
    exact ⟨_, s', by simp [engine.sent_of, chanReq_clone laws], h, w', k', v⟩
  case ChannelClose peer =>
    obtain ⟨s', h, w', k', v⟩ := sent_close_spec bi wi ai m c s wf peer
    exact ⟨_, s', by simp [engine.sent_of], h, w', k', v⟩
  case ChannelOpen sender window maxPacket ck =>
    obtain ⟨s', h, w', k', v⟩ := sent_open_spec bi wi ai m c s wf sender (u32 window)
      (u32 maxPacket) (chanType m ck)
    exact ⟨_, s', by simp [engine.sent_of], h, w', k', v⟩
  case ChannelOpenConfirmation recipient sender window maxPacket data =>
    obtain ⟨s', h, w', k', v⟩ := sent_confirm_spec bi wi ai m c s wf fitsNotices recipient sender
      (u32 window) (u32 maxPacket) (m.bytes data)
    exact ⟨_, s', by simp [engine.sent_of], h, w', k', v⟩
  all_goals
    exact nothing _ rfl (fun a => by simp [msg, SshSpec.sentEffects]) (by simp [engine.sent_of])

/-! ## Cutting data that no longer fits (owner decision 7) -/

theorem split_cut_spec (n : Std.U64) :
    ∃ k : Std.U64, step.split_cut n = ok k ∧ k.val = n.val - 13 := by
  have v : step.DATA_OVERHEAD_BYTES.val = 13 := by simp only [step.DATA_OVERHEAD_BYTES]; rfl
  unfold step.split_cut
  by_cases h : n > step.DATA_OVERHEAD_BYTES
  · have h' : step.DATA_OVERHEAD_BYTES.val ≤ n.val := by
      have := (UScalar.lt_equiv _ _).mp h; omega
    obtain ⟨k, hk, hkv⟩ := ok_of_spec (U64.sub_spec (x := n) (y := step.DATA_OVERHEAD_BYTES) h')
    exact ⟨k, by simp [h, hk], by rw [hkv.1, v]⟩
  · have h' : n.val ≤ 13 := by
      have : ¬ step.DATA_OVERHEAD_BYTES.val < n.val := fun e => h ((UScalar.lt_equiv _ _).mpr e)
      omega
    exact ⟨0#u64, by simp [h], by simp; omega⟩

/-- The data of a data message, as the spec reads it. -/
theorem dataMsg_of {m : Model B N M A} {x : types.Msg B N} {peer : UInt32}
    {kind : Option UInt32} {bytes : Ssh.Bytes} (e : msg m x = SshSpec.dataMsg peer kind bytes) :
    (∃ r d, x = .ChannelData r d ∧ peer = u32 r ∧ kind = none ∧ bytes = m.bytes d) ∨
      (∃ r k d, x = .ChannelExtendedData r k d ∧ peer = u32 r ∧ kind = some (u32 k) ∧
        bytes = m.bytes d) := by
  cases kind <;> cases x <;> simp_all [msg, SshSpec.dataMsg]

/-- `data_prefix`: the first `cut` octets of data longer than `cut`, as the
same kind of message; nothing for shorter data or another message. -/
theorem data_prefix_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config) {w : W}
    (laws : Laws bi wi ai m c w) (x : types.Msg B N) (cut : Std.U64) :
    ∃ r, step.data_prefix bi x cut = ok r ∧
      match r with
      | none => ∀ peer kind bytes, msg m x = SshSpec.dataMsg peer kind bytes →
          bytes.length ≤ cut.val
      | some p => ∃ peer kind bytes, msg m x = SshSpec.dataMsg peer kind bytes ∧
          cut.val < bytes.length ∧ msg m p = SshSpec.dataMsg peer kind (bytes.take cut.val) := by
  have b64 : ∀ u : Std.Usize, u.val < 2 ^ 64 := by
    intro u
    have h := u.hBounds
    simp only [UScalarTy.Usize_numBits_eq] at h
    rcases System.Platform.numBits_eq with e | e <;> rw [e] at h <;> omega
  have generic : ∀ d : B, ∃ sl, bi.coreconvertAsRefSelfSliceU8Inst.as_ref d = ok sl ∧
      sl.val.length = (m.bytes d).length ∧
      (UScalar.cast .U64 (Slice.len sl)).val = (m.bytes d).length := by
    intro d
    obtain ⟨sl, hsl, hslv⟩ := laws.asRef d
    have hl2 : sl.val.length = (m.bytes d).length := by rw [← hslv, List.length_map]
    have hlen : (Slice.len sl).val = (m.bytes d).length := by rw [Slice.len_val]; exact hl2
    refine ⟨sl, hsl, hl2, ?_⟩
    rw [← hlen]
    exact UScalar.cast_val_mod_pow_of_inBounds_eq .U64 (Slice.len sl) (by
      have h : sl.val.length < 2 ^ 64 := b64 (Slice.len sl)
      simp; omega)
  have piece : ∀ d : B, cut.val < (m.bytes d).length → ∃ p,
      bi.part d 0#usize (UScalar.cast .Usize cut) = ok p ∧ m.bytes p = (m.bytes d).take cut.val ∧
      (lift (UScalar.cast .Usize cut) : Result Std.Usize) = ok (UScalar.cast .Usize cut) := by
    intro d lt
    obtain ⟨sl, _, hl2, _⟩ := generic d
    have hb : cut.val < 2 ^ UScalarTy.Usize.numBits := by
      have h : sl.val.length < 2 ^ UScalarTy.Usize.numBits := (Slice.len sl).hBounds
      rw [hl2] at h
      omega
    have cv : (UScalar.cast .Usize cut).val = cut.val :=
      UScalar.cast_val_mod_pow_of_inBounds_eq .Usize cut (by
        simpa using hb)
    obtain ⟨p, hp, hpv⟩ := laws.part d 0#usize (UScalar.cast .Usize cut) (by simp) (by omega)
    exact ⟨p, hp, by rw [hpv, cv]; simp, rfl⟩
  cases x
  case ChannelData r d =>
    obtain ⟨sl, hsl, hl2, hcast⟩ := generic d
    by_cases short : (m.bytes d).length ≤ cut.val
    · have le : UScalar.cast .U64 (Slice.len sl) ≤ cut := by
        apply (UScalar.le_equiv _ _).mpr; rw [hcast]; exact short
      refine ⟨none, by simp [step.data_prefix, hsl, lift, hl2, show ¬ cut.val < (m.bytes d).length by omega], ?_⟩
      intro peer kind bytes e
      rcases dataMsg_of e with ⟨r', d', ex, -, -, rfl⟩ | ⟨r', k', d', ex, -⟩
      · cases ex; exact short
      · cases ex
    · have lt : cut.val < (m.bytes d).length := by omega
      have nle : ¬ UScalar.cast .U64 (Slice.len sl) ≤ cut := by
        intro h; have := (UScalar.le_equiv _ _).mp h; rw [hcast] at this; omega
      obtain ⟨p, hp, hpv, hl⟩ := piece d lt
      refine ⟨some (.ChannelData r p), by simp [step.data_prefix, hsl, lift, hl2, lt, hp], ?_⟩
      exact ⟨u32 r, none, m.bytes d, rfl, lt, by simp [msg, SshSpec.dataMsg, hpv]⟩
  case ChannelExtendedData r k d =>
    obtain ⟨sl, hsl, hl2, hcast⟩ := generic d
    by_cases short : (m.bytes d).length ≤ cut.val
    · have le : UScalar.cast .U64 (Slice.len sl) ≤ cut := by
        apply (UScalar.le_equiv _ _).mpr; rw [hcast]; exact short
      refine ⟨none, by simp [step.data_prefix, hsl, lift, hl2, show ¬ cut.val < (m.bytes d).length by omega], ?_⟩
      intro peer kind bytes e
      rcases dataMsg_of e with ⟨r', d', ex, -⟩ | ⟨r', k', d', ex, -, -, rfl⟩
      · cases ex
      · cases ex; exact short
    · have lt : cut.val < (m.bytes d).length := by omega
      have nle : ¬ UScalar.cast .U64 (Slice.len sl) ≤ cut := by
        intro h; have := (UScalar.le_equiv _ _).mp h; rw [hcast] at this; omega
      obtain ⟨p, hp, hpv, hl⟩ := piece d lt
      refine ⟨some (.ChannelExtendedData r k p), by simp [step.data_prefix, hsl, lift, hl2, lt, hp], ?_⟩
      exact ⟨u32 r, some (u32 k), m.bytes d, rfl, lt, by simp [msg, SshSpec.dataMsg, hpv]⟩
  all_goals
    refine ⟨none, by simp [step.data_prefix], ?_⟩
    intro peer kind bytes e
    rcases dataMsg_of e with ⟨r', d', ex, -⟩ | ⟨r', k', d', ex, -⟩ <;> cases ex

/-- `drop_data_prefix`: the data after the first `cut` octets, at most all of it. -/
theorem drop_data_prefix_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config) {w : W}
    (laws : Laws bi wi ai m c w) (x : types.Msg B N) (cut : Std.U64) (peer : UInt32)
    (kind : Option UInt32) (bytes : Ssh.Bytes) (e : msg m x = SshSpec.dataMsg peer kind bytes)
    (lt : cut.val < bytes.length) :
    ∃ x', step.drop_data_prefix bi x cut = ok x' ∧
      msg m x' = SshSpec.dataMsg peer kind (bytes.drop cut.val) := by
  have after : ∀ d : B, cut.val < (m.bytes d).length → ∃ t,
      step.data_after bi d cut = ok t ∧ m.bytes t = (m.bytes d).drop cut.val := by
    intro d lt
    obtain ⟨sl, hsl, hslv⟩ := laws.asRef d
    have hlen : (Slice.len sl).val = (m.bytes d).length := by
      rw [Slice.len_val, ← hslv, List.length_map]
    have cv : (UScalar.cast .Usize cut).val = cut.val :=
      UScalar.cast_val_mod_pow_of_inBounds_eq .Usize cut (by
        have h : sl.val.length < 2 ^ UScalarTy.Usize.numBits := (Slice.len sl).hBounds
        rw [show sl.val.length = (m.bytes d).length by rw [← hslv, List.length_map]] at h
        have hb : cut.val < 2 ^ UScalarTy.Usize.numBits := by omega
        simpa using hb)
    obtain ⟨t, ht, htv⟩ := laws.part d (UScalar.cast .Usize cut) (Slice.len sl)
      (by rw [cv, hlen]; omega) (by rw [hlen])
    refine ⟨t, by simp [step.data_after, lift, hsl, ht], ?_⟩
    rw [htv, cv, hlen]
    simp
  rcases dataMsg_of e with ⟨r, d, rfl, rfl, rfl, rfl⟩ | ⟨r, k, d, rfl, rfl, rfl, rfl⟩
  · obtain ⟨t, ht, htv⟩ := after d lt
    exact ⟨.ChannelData r t, by simp [step.drop_data_prefix, ht], by
      simp [msg, SshSpec.dataMsg, htv]⟩
  · obtain ⟨t, ht, htv⟩ := after d lt
    exact ⟨.ChannelExtendedData r k t, by simp [step.drop_data_prefix, ht], by
      simp [msg, SshSpec.dataMsg, htv]⟩

/-- The spec's cut prefix of the head of `ready` is sendable now
(`EngineStep.splitData`'s premises on the data). -/
def PrefixSendable (c : SshSpec.Config) (a : SshSpec.State) (peer : UInt32)
    (kind : Option UInt32) (bytes : Ssh.Bytes) : Prop :=
  SshSpec.splitCut c a.sendMaterial < bytes.length ∧
    c.codec.messageSendValid
      (SshSpec.dataMsg peer kind (bytes.take (SshSpec.splitCut c a.sendMaterial))) = true ∧
    c.codec.sendFits a.sendMaterial
      (SshSpec.dataMsg peer kind (bytes.take (SshSpec.splitCut c a.sendMaterial))) = true

/-- The target of `EngineStep.splitData`: the cut prefix is emitted and the
rest stays at the head of `ready`. -/
def afterSplit (c : SshSpec.Config) (a : SshSpec.State) (peer : UInt32) (kind : Option UInt32)
    (bytes : Ssh.Bytes) (rest : List SshSpec.Message) : SshSpec.State :=
  SshSpec.emit { a with ready := SshSpec.dataMsg peer kind (bytes.drop (SshSpec.splitCut c a.sendMaterial)) :: rest } (SshSpec.dataMsg peer kind (bytes.take (SshSpec.splitCut c a.sendMaterial)))

/-- `send_prefix` (owner decision 7): when the head of `ready` is data whose
`splitCut` prefix is sendable, the prefix is emitted and the rest stays at
the head in the same slot; otherwise nothing changes. -/
theorem send_prefix_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (laws : Laws bi wi ai m c s.world)
    (x : types.Msg B N) (tail : List (types.Msg B N)) (hxs : ringList s.ready = x :: tail)
    (fits : (ringList s.output).length < s.output.slots.val.length) :
    ∃ b s', step.Ssh.send_prefix bi wi ai s = ok (b, s') ∧
      (b = false → s' = s ∧ ∀ peer kind bytes, msg m x = SshSpec.dataMsg peer kind bytes →
        ¬ PrefixSendable c (view m c s) peer kind bytes) ∧
      (b = true → Wf s' ∧ Keeps s s' ∧ ∃ peer kind bytes,
        msg m x = SshSpec.dataMsg peer kind bytes ∧ PrefixSendable c (view m c s) peer kind bytes ∧
        view m c s' = afterSplit c (view m c s) peer kind bytes (tail.map (msg m))) := by
  obtain ⟨n, hn, hnv, _⟩ := laws.payloadLimit s.send_material
  obtain ⟨k, hk, hkv⟩ := split_cut_spec n
  have cutEq : k.val = SshSpec.splitCut c (view m c s).sendMaterial := by
    rw [hkv, hnv]; rfl
  have front := front_spec s.ready _ wf.ready
  rw [hxs] at front
  obtain ⟨r, hr, hrv⟩ := data_prefix_spec bi wi ai m c laws x k
  cases r with
  | none =>
    refine ⟨false, s, by simp [step.Ssh.send_prefix, hn, hk, front, hr], fun _ => ⟨rfl, ?_⟩,
      fun e => absurd e (by decide)⟩
    intro peer kind bytes e ps
    have := hrv peer kind bytes e
    rw [cutEq] at this
    exact absurd ps.1 (by omega)
  | some first =>
    obtain ⟨peer, kind, bytes, e, lt, hfirst⟩ := hrv
    have sd := sendable_spec bi wi ai m c s laws first
    rw [hfirst] at sd
    cases hok : (c.codec.messageSendValid (SshSpec.dataMsg peer kind (bytes.take k.val)) &&
        c.codec.sendFits (view m c s).sendMaterial (SshSpec.dataMsg peer kind (bytes.take k.val)))
    · refine ⟨false, s, by simp [step.Ssh.send_prefix, hn, hk, front, hr, sd, hok],
        fun _ => ⟨rfl, ?_⟩, fun e => absurd e (by decide)⟩
      intro peer' kind' bytes' e' ps
      rw [e] at e'
      have same : peer = peer' ∧ kind = kind' ∧ bytes = bytes' := by
        cases kind <;> cases kind' <;> simp_all [SshSpec.dataMsg]
      obtain ⟨rfl, rfl, rfl⟩ := same
      obtain ⟨_, v, f⟩ := ps
      rw [← cutEq] at v f
      simp [v, f] at hok
    · obtain ⟨valid', fits'⟩ := Bool.and_eq_true_iff.mp hok
      obtain ⟨back, hfm, hback⟩ := front_mut_spec s.ready x tail (by rw [← hxs]; exact wf.ready)
      obtain ⟨x', hdrop, hx'⟩ := drop_data_prefix_spec bi wi ai m c laws x k peer kind bytes e lt
      obtain ⟨hheld, hlen⟩ := hback x'
      let s0 : engine.Ssh B W A N M := { s with ready := back (some x') }
      have w0 : Wf s0 := { wf with ready := ringWf_of_holds hheld,
                                   caps := wf.caps.keep rfl rfl rfl rfl hlen rfl rfl rfl }
      obtain ⟨s1, he, w1, k1, v1, -, -, -, -⟩ := emit_spec bi wi ai m c s0 w0 laws fits first
      refine ⟨true, s1, ?_, fun e => absurd e (by decide), fun _ => ⟨w1, Keeps.trans (⟨rfl, rfl⟩ : Keeps s s0) k1, peer, kind, bytes, e,
        ⟨by rw [← cutEq]; exact lt, by rw [← cutEq]; exact valid', by rw [← cutEq]; exact fits'⟩,
        ?_⟩⟩
      · have he' : engine.Ssh.emit bi wi ai { s with ready := back (some x') } first = ok s1 := he
        simp [step.Ssh.send_prefix, hn, hk, front, hr, sd, hok, hfm, hdrop, he']
      · rw [v1, hfirst]
        unfold afterSplit
        rw [← cutEq]
        congr 1
        simp [view, s0, ringList_of_holds hheld, hx', cutEq]

end SshRefines

#print axioms SshRefines.sent_service_spec
#print axioms SshRefines.send_prefix_spec
