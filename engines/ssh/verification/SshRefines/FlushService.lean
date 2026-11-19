import SshRefines.SentChannel
import SshSatisfiable.OutgoingCapacity
import SshMemory.ReadyData

/-! # The service queue's flush (RFC 4253 sections 6.1, 7.1, 7.3; RFC 4254)

`sent_service_spec`: the effects of sending any message the service queue
holds are the spec's (`SshSpec.sentEffects`). The room and machine limits
each arm needs are asked only for the messages that use them.

`send_prefix_spec` (owner decision 7): data the framing no longer carries
whole is sent from its own slot, the `splitCut` prefix first.

`flushService_refines`, both sides: `EngineStep.flushService` (a head sent
whole, `flush_whole`), `splitData` (the cut prefix), `serviceKeysSpent`
(only the last sequence number under the current keys is left, RFC 4251
section 9.3.3), `outputFailure` (a
non-data head the codec cannot send), and no step otherwise (closed, empty,
or the send conditions `SendOpen` fail). A data head whose cut prefix is not
sendable cannot occur: data in the service queue is sendable in every
reachable state (`SshSpec.Memory.reachable_data`), so under
`Config.DataBounds` the prefix of data that does not fit whole is sendable
(`SshSpec.Memory.data_head_moves` states this on the spec side). Its
machine limits (`ServiceFits`, owner decision 1) are on the spec state and
asked only for the head that uses them. The global reply room comes from the
spec's pending-global accounting (`Outgoing.reachable_bound`). -/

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
    (fits : (ringList s.output).length < s.output.slots.val.length)
    (count : s.sent_under_keys.val < SshSpec.packetLimit) :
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
      obtain ⟨s1, he, w1, k1, v1, -, -, -, -⟩ := emit_spec bi wi ai m c s0 w0 laws fits first count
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

/-! ## The flush of the service queue -/

/-- RFC 4253 sections 7.1, 7.3 (`SshSpec.maySendService`). -/
theorem may_send_service_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) :
    engine.Ssh.may_send_service bi wi ai s = ok (SshSpec.maySendService (view m c s)) := by
  unfold engine.Ssh.may_send_service SshSpec.maySendService
  cases hm : s.send_material with
  | none => simp [view, hm, core.option.Option.is_none]
  | some x =>
    cases hx : s.exchange with
    | none => simp [view, hm, hx, core.option.Option.is_none]
    | some y =>
      cases ho : y.own_sent <;> cases hn : y.sent_newkeys <;>
        simp [view, hm, hx, ho, hn, exchange, core.option.Option.is_none]

theorem is_data_of {m : Model B N M A} {x : types.Msg B N}
    (h : ∃ peer kind bytes, msg m x = SshSpec.dataMsg peer kind bytes) : step.is_data x = ok true := by
  obtain ⟨peer, kind, bytes, e⟩ := h
  rcases dataMsg_of e with ⟨r, d, rfl, -⟩ | ⟨r, k, d, rfl, -⟩ <;> rfl

theorem is_data_not {m : Model B N M A} {x : types.Msg B N}
    (h : ¬ ∃ peer kind bytes, msg m x = SshSpec.dataMsg peer kind bytes) :
    step.is_data x = ok false := by
  cases x
  case ChannelData r d => exact absurd ⟨u32 r, none, m.bytes d, rfl⟩ h
  case ChannelExtendedData r k d => exact absurd ⟨u32 r, some (u32 k), m.bytes d, rfl⟩ h
  all_goals rfl

/-- The service queue's send conditions (`EngineStep.flushService` and
`splitData`). -/
def SendOpen (c : SshSpec.Config) (a : SshSpec.State) : Prop :=
  SshSpec.outputRoom c a ∧ SshSpec.noticeRoom c a ∧ a.unaccounted = none ∧
    SshSpec.maySendService a = true

theorem send_service_shut (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (ag : Agrees s.settings c) (b : Bool)
    (shut : ¬ SendOpen c (view m c s)) : step.Ssh.send_service bi wi ai s b = ok (none, s) := by
  have ors := output_room_spec bi wi ai c s wf ag
  have nrs := notice_room_spec bi wi ai c s wf ag
  have mss := may_send_service_spec bi wi ai m c s
  unfold SendOpen SshSpec.outputRoom SshSpec.noticeRoom at shut
  simp only [view, List.length_map] at shut
  unfold step.Ssh.send_service
  by_cases ro : (ringList s.output).length < c.outputLimit
  · by_cases rn : (ringList s.notices).length < c.noticeLimit
    · by_cases ru : s.unaccounted = none
      · have rm : SshSpec.maySendService (view m c s) = false := by
          cases h : SshSpec.maySendService (view m c s)
          · rfl
          · exact absurd ⟨ro, rn, by simp [ru], by simpa [view] using h⟩ shut
        simp [ors, ro, nrs, rn, ru, core.option.Option.is_some, mss, rm]
      · have : s.unaccounted.isSome = true := by
          cases h : s.unaccounted <;> simp_all
        simp [ors, ro, nrs, rn, core.option.Option.is_some, this]
    · simp [ors, ro, nrs, rn]
  · simp [ors, ro]

/-- The machine limits of owner decision 1 for sending the head of `ready`,
on the spec state, each asked only for the head that uses it. -/
structure ServiceFits (a : SshSpec.State) : Prop where
  failure : ∀ names, a.ready.head? = some (.userauthFailure names false) → FailureFits a
  remote : ∀ reply addr port,
    a.ready.head? = some (.globalRequest reply (.tcpipForward addr port)) → RemoteFits a
  requests : ∀ peer r, a.ready.head? = some (.channelRequest peer true r) → RequestsOutFits a peer

/-- A head of `ready` that may be sent whole: `EngineStep.flushService`, or
no step when the send conditions do not hold. -/
theorem flush_whole (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config) (valid : c.Valid)
    (s : engine.Ssh B W A N M) (r : Rel m c s (view m c s))
    (laws : Laws bi wi ai m c s.world) (fitsA : ServiceFits (view m c s))
    (x : types.Msg B N) (tail : List (types.Msg B N)) (hxs : ringList s.ready = x :: tail)
    (head : (view m c s).ready = msg m x :: tail.map (msg m))
    (live : (view m c s).closed = false)
    (hok : (c.codec.messageSendValid (msg m x) &&
        c.codec.sendFits (view m c s).sendMaterial (msg m x)) = true)
    (hks : SshSpec.keysSpent (view m c s) = false)
    (hstep : step.Ssh.step bi wi ai s .FlushService = step.Ssh.send_service bi wi ai s true) :
    StepRefines bi wi ai m c .FlushService .flushService s (view m c s) := by
  have wf := r.wf
  have ag := r.agrees
  obtain ⟨valid', fits'⟩ := Bool.and_eq_true_iff.mp hok
  have count := count_of_fresh hks
  by_cases go : SendOpen c (view m c s)
  case neg =>
    refine not_taken (by rw [hstep]; exact send_service_shut bi wi ai m c s wf ag true go) ?_
    rintro ⟨t, st⟩
    cases st with
    | serviceKeysSpent _ _ _ _ spent =>
      rw [hks] at spent
      cases spent
    | flushService _ _ _ room notices accounted _ _ allowed _ _ =>
      exact go ⟨room, notices, accounted, allowed⟩
    | splitData _ _ _ _ _ room notices accounted _ _ allowed _ _ _ _ =>
      exact go ⟨room, notices, accounted, allowed⟩
    | outputFailure m' tail' _ head' bad _ _ =>
      rw [head] at head'
      obtain ⟨rfl, -⟩ := List.cons.inj head'
      rcases bad with b | b <;> simp_all
  obtain ⟨room, notices, accounted, allowed⟩ := go
  have ors := output_room_spec bi wi ai c s wf ag
  have nrs := notice_room_spec bi wi ai c s wf ag
  have mss := may_send_service_spec bi wi ai m c s
  have ro : (ringList s.output).length < c.outputLimit := by
    simpa [SshSpec.outputRoom, view] using room
  have rn : (ringList s.notices).length < c.noticeLimit := by
    simpa [SshSpec.noticeRoom, view] using notices
  have hun : s.unaccounted = none := by simpa [view] using accounted
  have kind : SshSpec.Memory.nonKex (msg m x) = true := by
    have all := SshSpec.Memory.reachable_ready_nonKex r.reach
    rw [head, List.all_cons, Bool.and_eq_true] at all
    exact all.1
  obtain ⟨r', hpop, hheld, hlen⟩ := pop_spec s.ready _ wf.ready
  rw [hxs] at hpop hheld
  let s0 : engine.Ssh B W A N M := { s with ready := r' }
  have w0 : Wf s0 := { wf with ready := ringWf_of_holds hheld,
                               caps := wf.caps.keep rfl rfl rfl rfl hlen rfl rfl rfl }
  have co := wf.caps.output
  have cn := wf.caps.notices
  rw [← ag.outputLimit] at co
  rw [← ag.noticeLimit] at cn
  obtain ⟨s1, he, w1, k1, v1, n1, _, o1, l1⟩ := emit_spec bi wi ai m c s0 w0 laws
    (by simp only [s0]; omega) x count
  have hv1 : view m c s1 =
      SshSpec.emit { view m c s with ready := tail.map (msg m) } (msg m x) := by
    rw [v1]
    simp [view, s0, ringList_of_holds hheld]
  have laws1 : Laws bi wi ai m c s1.world := by rw [k1.world]; exact laws
  have globalLen : (ringList s1.global_out).length = (ringList s.global_out).length := by
    have := congrArg (fun a => a.globalOut.length) hv1
    simpa [view, SshSpec.emit] using this
  have globalSlots : s1.global_out.slots.val.length = c.globalLimit := by
    rw [w1.caps.globalOut, k1.settings, ag.globalLimit]
  obtain ⟨sent, s2, hsent, hs2, w2, k2, v2⟩ := sent_service_spec bi wi ai m c s1 w1 laws1
    (by rw [k1.settings]; exact ag) x kind
    (by rw [o1, l1]; simp only [s0]; omega) (by rw [n1]; simp only [s0]; omega)
    (by
      intro names e
      have := fitsA.failure names (by rw [head, e]; rfl)
      unfold FailureFits at this ⊢
      rw [hv1]
      exact this)
    (by
      intro q e
      subst e
      have bound := SshSpec.Capacity.Outgoing.reachable_bound c _ r.reach
      rw [SshSpec.pendingGlobalReplies, head] at bound
      simp only [msg, SshSpec.globalRequests, List.filterMap_cons, List.length_cons] at bound
      have gl : (view m c s).globalOut.length = (ringList s.global_out).length := by
        simp [view]
      rw [globalLen, globalSlots]
      omega)
    (by
      intro reply q e tcp
      subst e
      obtain ⟨addr, port, rfl⟩ := tcp
      have := fitsA.remote reply (m.bytes addr) (u32 port) (by rw [head]; rfl)
      unfold RemoteFits at this ⊢
      rw [hv1]
      exact this)
    (by
      intro peer q e
      subst e
      have := fitsA.requests (u32 peer) (chanReq m q) (by rw [head]; rfl)
      unfold RequestsOutFits at this ⊢
      rw [hv1]
      exact this)
  refine taken (s' := s2) (obs := .None) r
    (by
      rw [hstep]
      simp [step.Ssh.send_service, ors, ro, nrs, rn, hun, mss, allowed,
        engine.Ssh.flush_service, hpop, hsent, s0] at he ⊢
      simp [he, hs2])
    w2 (k2.settings.trans k1.settings) (k2.world.trans k1.world) ?_
  have st := SshSpec.Transition.step _ .flushService _ valid
    (SshSpec.EngineStep.flushService (view m c s) (msg m x) (tail.map (msg m)) live room notices
      accounted head hks allowed valid' fits')
  have after : view m c s2 = SshSpec.flushService c (view m c s) := by
    rw [v2, hv1]
    simp only [SshSpec.flushService, head]
  rw [after]
  simpa [observation, SshSpec.observe] using st

/-- RFC 4253 sections 6.1, 7.1, 7.3, 11.1, RFC 4254 section 5.2 (owner
decision 7): the service queue's flush refines `EngineStep.flushService`,
`splitData` and `outputFailure`, both ways. -/
theorem flushService_refines (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config) (valid : c.Valid)
    (s : engine.Ssh B W A N M) (a : SshSpec.State) (r : Rel m c s a)
    (laws : Laws bi wi ai m c s.world) (fitsA : ServiceFits a) :
    StepRefines bi wi ai m c .FlushService .flushService s a := by
  have hv := r.view
  subst hv
  have wf := r.wf
  have ag := r.agrees
  by_cases hc : s.closed
  · refine not_taken (by simp [step.Ssh.step, step.Ssh.on_flush_service, hc]) ?_
    rintro ⟨t, st⟩
    cases st <;> simp_all [view]
  have front := front_spec s.ready _ wf.ready
  have live : (view m c s).closed = false := by simpa [view] using hc
  cases hxs : ringList s.ready with
  | nil =>
    refine not_taken (by simp [step.Ssh.step, step.Ssh.on_flush_service, hc, front, hxs]) ?_
    rintro ⟨t, st⟩
    cases st <;> simp_all [view]
  | cons x tail =>
  have head : (view m c s).ready = msg m x :: tail.map (msg m) := by simp [view, hxs]
  rw [hxs] at front
  have sd := sendable_spec bi wi ai m c s laws x
  have hcf : s.closed = false := by simpa using hc
  have ksp := keys_spent_spec bi wi ai m c s
  cases hks : SshSpec.keysSpent (view m c s)
  case true =>
    -- RFC 4251 section 9.3.3: the last sequence number carries the DISCONNECT.
    obtain ⟨b, hb⟩ : ∃ b, step.is_data x = ok b := by cases x <;> exact ⟨_, rfl⟩
    obtain ⟨s', h, w', k, v⟩ := disconnect_live bi wi ai r hcf laws engine.KEY_EXCHANGE_FAILED
    refine taken (s' := s') (obs := .None) r
      (by simp [step.Ssh.step, step.Ssh.on_flush_service, hc, front, hb, sd, ksp, hks, h])
      w' k.settings k.world ?_
    have st := SshSpec.Transition.step _ .flushService _ valid
      (SshSpec.EngineStep.serviceKeysSpent (view m c s) (msg m x) (tail.map (msg m)) live head
        hks)
    rw [v, key_exchange_failed]
    simpa [observation, SshSpec.observe] using st
  by_cases hd : ∃ peer kind bytes, msg m x = SshSpec.dataMsg peer kind bytes
  case neg =>
    have isd := is_data_not hd
    cases hok : (c.codec.messageSendValid (msg m x) &&
        c.codec.sendFits (view m c s).sendMaterial (msg m x))
    · -- RFC 4253 sections 6.1, 11.1: a service message the codec cannot send.
      obtain ⟨s', h, w', k, v⟩ := disconnect_live bi wi ai r hcf laws engine.PROTOCOL_ERROR
      refine taken (s' := s') (obs := .None) r
        (by simp [step.Ssh.step, step.Ssh.on_flush_service, hc, front, isd, sd, ksp, hks, hok, h])
        w' k.settings k.world ?_
      have bad : c.codec.messageSendValid (msg m x) = false ∨
          c.codec.sendFits (view m c s).sendMaterial (msg m x) = false := by
        cases h1 : c.codec.messageSendValid (msg m x) <;> simp_all
      have st := SshSpec.Transition.step _ .flushService _ valid
        (SshSpec.EngineStep.outputFailure (view m c s) (msg m x) (tail.map (msg m)) live head bad
          (fun r d e => hd ⟨r, none, d, e⟩) (fun r k d e => hd ⟨r, some k, d, e⟩))
      rw [v, protocol_error]
      simpa [observation, SshSpec.observe] using st
    · exact flush_whole bi wi ai m c valid s r laws fitsA x tail hxs head live hok hks
        (by simp [step.Ssh.step, step.Ssh.on_flush_service, hc, front, isd, sd, ksp, hks, hok])
  case pos =>
    have isd := is_data_of hd
    cases hok : (c.codec.messageSendValid (msg m x) &&
        c.codec.sendFits (view m c s).sendMaterial (msg m x))
    · -- RFC 4254 section 5.2 (owner decision 7): data the framing no longer carries whole.
      have hstep : step.Ssh.step bi wi ai s .FlushService = step.Ssh.send_service bi wi ai s false := by
        simp [step.Ssh.step, step.Ssh.on_flush_service, hc, front, isd, sd, ksp, hks, hok]
      have whole : c.codec.messageSendValid (msg m x) = false ∨
          c.codec.sendFits (view m c s).sendMaterial (msg m x) = false := by
        cases h1 : c.codec.messageSendValid (msg m x) <;> simp_all
      by_cases go : SendOpen c (view m c s)
      case neg =>
        refine not_taken (by rw [hstep]; exact send_service_shut bi wi ai m c s wf ag false go) ?_
        rintro ⟨t, st⟩
        cases st with
        | serviceKeysSpent _ _ _ _ spent =>
          rw [hks] at spent
          cases spent
        | flushService m' tail' _ room notices accounted head' _ allowed v f =>
          rw [head] at head'
          obtain ⟨rfl, -⟩ := List.cons.inj head'
          rw [v, f] at hok
          simp at hok
        | splitData _ _ _ _ _ room notices accounted _ _ allowed _ _ _ _ =>
          exact go ⟨room, notices, accounted, allowed⟩
        | outputFailure m' tail' _ head' _ notData notExt =>
          rw [head] at head'
          obtain ⟨rfl, -⟩ := List.cons.inj head'
          obtain ⟨peer, kind, bytes, e⟩ := hd
          cases kind with
          | none => exact notData peer bytes e
          | some k => exact notExt peer k bytes e
      obtain ⟨room, notices, accounted, allowed⟩ := go
      have ors := output_room_spec bi wi ai c s wf ag
      have nrs := notice_room_spec bi wi ai c s wf ag
      have mss := may_send_service_spec bi wi ai m c s
      have ro : (ringList s.output).length < c.outputLimit := by
        simpa [SshSpec.outputRoom, view] using room
      have rn : (ringList s.notices).length < c.noticeLimit := by
        simpa [SshSpec.noticeRoom, view] using notices
      have hun : s.unaccounted = none := by simpa [view] using accounted
      have co := wf.caps.output
      rw [← ag.outputLimit] at co
      obtain ⟨b, s', hsp, hfalse, htrue⟩ := send_prefix_spec bi wi ai m c s wf laws x tail hxs
        (by omega) (count_of_fresh hks)
      have hgate : step.Ssh.send_service bi wi ai s false =
          (if b then ok (some step.Observation.None, s') else ok (none, s')) := by
        simp [step.Ssh.send_service, ors, ro, nrs, rn, hun, mss, allowed, hsp]
      cases b with
      | false =>
        -- Unreachable: data in the service queue is sendable in every reachable
        -- state (`reachable_data`), so data that does not fit whole has a
        -- sendable cut prefix (`Config.DataBounds`).
        exfalso
        obtain ⟨-, nos⟩ := hfalse rfl
        obtain ⟨peer, kind, bytes, e⟩ := hd
        have ok : c.codec.messageSendValid (SshSpec.dataMsg peer kind bytes) = true :=
          SshSpec.Memory.reachable_data r.reach _ (by rw [head, e]; exact List.mem_cons_self)
            (by cases kind <;> rfl)
        rw [e] at whole
        have nofit : c.codec.sendFits (view m c s).sendMaterial
            (SshSpec.dataMsg peer kind bytes) = false := by
          rcases whole with h | h
          · rw [ok] at h; exact absurd h (by decide)
          · exact h
        exact nos peer kind bytes e ⟨valid.cut_lt _ _ _ _ nofit,
          (valid.cut_valid ok _
            (Nat.lt_of_lt_of_le (by decide) (valid.split_fits _ 0 none []).2)
            (valid.cut_lt _ _ _ _ nofit)).1,
          (valid.split_fits _ _ _ _).1⟩
      | true =>
        obtain ⟨w', k', peer, kind, bytes, e, ⟨cut, v', f'⟩, hv'⟩ := htrue rfl
        refine taken (s' := s') (obs := .None) r (by rw [hstep, hgate]; rfl) w' k'.settings
          k'.world ?_
        rw [e] at head whole
        have st := SshSpec.Transition.step _ .flushService _ valid
          (SshSpec.EngineStep.splitData (view m c s) peer bytes (tail.map (msg m)) kind live room
            notices accounted head hks allowed whole cut v' f')
        rw [hv']
        simpa [observation, SshSpec.observe, afterSplit] using st
    · exact flush_whole bi wi ai m c valid s r laws fitsA x tail hxs head live hok hks
        (by simp [step.Ssh.step, step.Ssh.on_flush_service, hc, front, isd, sd, ksp, hks, hok])

end SshRefines

#print axioms SshRefines.sent_service_spec
#print axioms SshRefines.send_prefix_spec
#print axioms SshRefines.flushService_refines
