import TcpLayer.Effect.Cookie.CookieOverflow
import TcpLayer.Effect.Cookie.CookieOf
import TcpLayer.Effect.Cookie.Validate
import TcpLayer.Effect.Cookie.Issue
import TcpLayer.Effect.Cookie.Encode
import TcpLayer.Effect.Tcp.PersistentListenerSlot
import TcpLayer.Effect.Tcp.QueueOwed
import TcpLayer.Effect.Tcp.BoundToPeer
import TcpLayer.Effect.Tcp.EndsOf
import TcpLayer.Effect.Tcp.MappedSource
import TcpLayer.Effect.Conn.DeviceMss
import TcpLayer.Lemmas.Queue.QueueOwedExact
import Endpoints
import StorageLaws
import TcpLayer.Effect.Cookie.SentAt

/-! # `cookie_overflow` always answers

On a host whose rows and owed ring are read through lawful storage, with the
ring's start inside it, its length at most its capacity and the capacity at
most half the address space (`ClockInv`), every call `cookie_overflow` makes
answers, so it answers too (`cookie_overflow_total`). A step that has found no
row can therefore split on what it answers: none (the CLOSED path), a queued
cookie, a held confirmation, or the owed ring full at a cookie.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerCookieTotal

variable {M Bf Rn Rw Ow : Type}

theorem encode_total (codec : cookie.CookieCodec) (ends : conn.Ends) (isn : U32) (e : U64) (b : U32) :
    ∃ tok, cookie.CookieCodec.encode codec ends isn e b = ok tok := by
  obtain ⟨⟨k0, k1⟩, hk⟩ := EndpointsProofs.siphash_fold_key_total codec.key
  obtain ⟨v, hv⟩ := EndpointsProofs.siphash24_total k0 k1 (TcpEffect.Cookie.messageSlice ends isn e b)
  exact ⟨_, by rw [TcpEffect.Cookie.encode_eq, hk, Library.bind_ok_pair, hv, bind_ok]⟩

theorem validate_total (codec : cookie.CookieCodec) (ends : conn.Ends) (isn token : U32) (now : U64) :
    ∃ r, cookie.CookieCodec.validate codec ends isn token now = ok r := by
  obtain ⟨cur, hcur⟩ := encode_total codec ends isn (TcpEffect.Cookie.epochOf now)
    (TcpEffect.Cookie.bucketBits token)
  by_cases same : token = cur
  · exact ⟨_, (TcpEffect.Cookie.validate_effect codec ends isn token now _).mpr (.thisEpoch hcur same)⟩
  by_cases first : TcpEffect.Cookie.epochOf now = 0#u64
  · exact ⟨_, (TcpEffect.Cookie.validate_effect codec ends isn token now _).mpr
      (.firstEpoch hcur same first)⟩
  have hpos : 1 ≤ (TcpEffect.Cookie.epochOf now).val := by
    rcases Nat.eq_zero_or_pos (TcpEffect.Cookie.epochOf now).val with h | h
    · exact absurd (UScalar.eq_of_val_eq (by simpa using h)) first
    · exact h
  obtain ⟨before, hb, -⟩ := Library.ok_of_spec
    (UScalar.sub_spec (x := TcpEffect.Cookie.epochOf now) (y := 1#u64) (by simpa using hpos))
  obtain ⟨ear, hear⟩ := encode_total codec ends isn before (TcpEffect.Cookie.bucketBits token)
  by_cases sameB : token = ear
  · exact ⟨_, (TcpEffect.Cookie.validate_effect codec ends isn token now _).mpr
      (.previousEpoch hcur same first hb hear sameB)⟩
  · exact ⟨_, (TcpEffect.Cookie.validate_effect codec ends isn token now _).mpr
      (.neither hcur same first hb hear sameB)⟩

theorem cookie_of_total {mem : memory.Memory M Bf Rn Rw Ow} (s : Tcp M Bf Rn Rw Ow) (ends : conn.Ends)
    (seg : arrive.Seg) (now : U64) :
    ∃ r, cookie.Tcp.cookie_of mem s ends seg now = ok r := by
  cases sent : s.cookieSentAt with
  | none => exact ⟨_, (TcpEffect.Cookie.cookie_of_effect mem s ends seg now _).mpr (.noCookieSent sent)⟩
  | some at_ =>
    by_cases flags : TcpEffect.Cookie.ackOnly seg = arrive.ACK
    · by_cases old : 120000#u64 ≤ TcpEffect.Cookie.cookieAge now at_
      · exact ⟨_, (TcpEffect.Cookie.cookie_of_effect mem s ends seg now _).mpr (.tooOld sent flags old)⟩
      · have fresh : TcpEffect.Cookie.cookieAge now at_ < 120000#u64 := by
          have := (show ¬ (120000#u64 : U64).val ≤ (TcpEffect.Cookie.cookieAge now at_).val from old)
          show (TcpEffect.Cookie.cookieAge now at_).val < (120000#u64 : U64).val; omega
        cases keyed : s.cookies with
        | none =>
          exact ⟨_, (TcpEffect.Cookie.cookie_of_effect mem s ends seg now _).mpr
            (.noKey sent flags fresh keyed)⟩
        | some codec =>
          obtain ⟨r1, hv1⟩ := validate_total codec ends (core.num.U32.wrapping_sub seg.seq 1#u32)
            (core.num.U32.wrapping_sub seg.ack 1#u32) now
          cases r1 with
          | some mss =>
            exact ⟨_, (TcpEffect.Cookie.cookie_of_effect mem s ends seg now _).mpr
              (.validated sent flags fresh keyed hv1)⟩
          | none =>
            obtain ⟨r2, hv2⟩ := validate_total codec ends seg.seq
              (core.num.U32.wrapping_sub seg.ack 1#u32) now
            cases r2 with
            | some mss =>
              exact ⟨_, (TcpEffect.Cookie.cookie_of_effect mem s ends seg now _).mpr
                (.probed sent flags fresh keyed hv1 hv2)⟩
            | none =>
              exact ⟨_, (TcpEffect.Cookie.cookie_of_effect mem s ends seg now _).mpr
                (.invalid sent flags fresh keyed hv1 hv2)⟩
    · exact ⟨_, (TcpEffect.Cookie.cookie_of_effect mem s ends seg now _).mpr (.wrongFlags sent flags)⟩

theorem syn_ack_total (codec : cookie.CookieCodec) (ends : conn.Ends) (isn : U32) (peerMss adv : U16)
    (now : U64) : ∃ r, cookie.CookieCodec.syn_ack codec ends isn peerMss adv now = ok r := by
  by_cases zero : adv = 0#u16
  · exact ⟨_, (TcpEffect.Cookie.syn_ack_effect codec ends isn peerMss adv now _).mpr (.zeroMss zero)⟩
  cases hb : TcpEffect.Cookie.bucketOf (TcpEffect.Cookie.tableOf ends.network) peerMss with
  | none =>
    have issue := (TcpEffect.Cookie.issue_effect codec ends isn peerMss now _).mpr (.below hb)
    exact ⟨_, (TcpEffect.Cookie.syn_ack_effect codec ends isn peerMss adv now _).mpr
      (.noBucket zero issue)⟩
  | some b =>
    obtain ⟨tok, henc⟩ := encode_total codec ends isn (TcpEffect.Cookie.epochOf now) b
    have issue := (TcpEffect.Cookie.issue_effect codec ends isn peerMss now _).mpr (.token hb henc)
    exact ⟨_, (TcpEffect.Cookie.syn_ack_effect codec ends isn peerMss adv now _).mpr
      (.reply zero issue)⟩

theorem queue_owed_total {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    (s : Tcp M Bf Rn Rw Ow) (item : Owed)
    (hcap_ok : ((owedLaw laws).view s.owed).length ≤ Usize.max / 2)
    (hstart : s.owed_start.val < ((owedLaw laws).view s.owed).length)
    (hlen : s.owed_len.val ≤ ((owedLaw laws).view s.owed).length) :
    ∃ r, Tcp.queue_owed mem s item = ok r := by
  by_cases room : s.owed_len.val < ((owedLaw laws).view s.owed).length
  · obtain ⟨s2, hq, -⟩ := queue_owed_exact (laws := laws) s item hcap_ok hstart room
    exact ⟨_, hq⟩
  · obtain ⟨back, hmut, -⟩ := (owedLaw laws).as_mut s.owed
    have noRoom : Slice.len ((owedLaw laws).view s.owed) ≤ s.owed_len := by
      show (Slice.len _).val ≤ s.owed_len.val
      rw [Slice.len_val]; omega
    exact ⟨_, (TcpEffect.queue_owed_effect mem s item _).mpr (.full hmut noRoom)⟩

theorem persistent_listener_slot_total {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s : Tcp M Bf Rn Rw Ow) (network : fictionet_proto_tcp.segment.Network) (port : U16) {n : Usize}
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n) :
    ∃ out, Tcp.persistent_listener_slot mem s network port = ok out := by
  obtain ⟨out, search⟩ := Loop.LoopFirst.exists_of_step (n := n) (dflt := none) (start := 0#usize)
    (Skip := TcpEffect.SlotSkip mem s.rows network port) (Hit := TcpEffect.SlotHit mem s.rows network port)
    (fun j _ _ => by
      obtain ⟨o, -, read, -⟩ := laws.1 s.rows j
      cases o with
      | none => exact .inl (.empty read)
      | some row =>
        cases lp : row.listener_port with
        | none => exact .inl (.noPort read lp)
        | some held =>
          by_cases other : held = port
          · subst other
            cases orph : row.orphaned with
            | true => exact .inl (.released read lp orph)
            | false =>
              by_cases st : row.incarnation.state = .Closed
              · exact .inl (.closed read lp orph st)
              · obtain ⟨b, hb⟩ : ∃ b, bound_to_peer row.bound network = ok b := by
                  rw [TcpEffect.bound_to_peer_eq]
                  cases row.bound <;> cases network <;> exact ⟨_, rfl⟩
                cases b with
                | true => exact .inr ⟨_, .holds read lp orph st hb⟩
                | false => exact .inl (.unbound read lp orph st hb)
          · exact .inl (.otherPort read lp other))
  exact ⟨out, (TcpEffect.persistent_listener_slot_effect mem s network port out).mpr (.scan count search)⟩

/-- `cookie_overflow` answers on a host with lawful storage and an owed ring
inside its arena. -/
theorem cookie_overflow_total {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    (s : Tcp M Bf Rn Rw Ow) (network : fictionet_proto_tcp.segment.Network)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (now : U64) (mtu : U32)
    {n : Usize} (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (hcap_ok : ((owedLaw laws).view s.owed).length ≤ Usize.max / 2)
    (hstart : s.owed_start.val < ((owedLaw laws).view s.owed).length)
    (hlen : s.owed_len.val ≤ ((owedLaw laws).view s.owed).length) :
    ∃ r, cookie.Tcp.cookie_overflow mem s network decoded seg now mtu = ok r := by
  have eff := TcpEffect.Cookie.cookie_overflow_effect mem s network decoded seg now mtu
  cases keyed : s.cookies with
  | none => exact ⟨_, (eff _).mpr (.noKey keyed)⟩
  | some codec =>
    obtain ⟨slotOut, slot⟩ := persistent_listener_slot_total laws.rows s network
      decoded.fields.destination_port count
    cases slotOut with
    | none => exact ⟨_, (eff _).mpr (.unbound keyed slot)⟩
    | some at_ =>
      obtain ⟨ends, endsOf⟩ : ∃ ends, ends_of network decoded.fields.source_port
          decoded.fields.destination_port = ok ends := by
        rw [TcpEffect.ends_of_eq]; cases network <;> exact ⟨_, rfl⟩
      by_cases syn : TcpEffect.Cookie.synOnly seg = arrive.SYN
      · cases hmap : TcpEffect.mappedOf network with
        | true =>
          exact ⟨_, (eff _).mpr (.mapped keyed slot endsOf syn
            (by rw [TcpEffect.mapped_source_eq, hmap]))⟩
        | false =>
          have unmapped : mapped_source network = ok false := by
            rw [TcpEffect.mapped_source_eq, hmap]
          obtain ⟨route, dev⟩ : ∃ route, conn.device_mss network mtu = ok route :=
            ⟨_, TcpEffect.device_mss_eq network mtu⟩
          by_cases small : route < 4#u64
          · exact ⟨_, (eff _).mpr (.noRoute keyed slot endsOf syn dev small unmapped)⟩
          · obtain ⟨reply?, hsa⟩ := syn_ack_total codec ends seg.seq
              (TcpEffect.Cookie.peerMssOf network decoded) (TcpEffect.Cookie.advertisedOf route) now
            cases reply? with
            | none => exact ⟨_, (eff _).mpr (.noBucket keyed slot endsOf syn dev small hsa unmapped)⟩
            | some reply =>
              obtain ⟨⟨b, s1⟩, hq⟩ := queue_owed_total (laws := laws) s
                (TcpEffect.Cookie.cookieOwed ends reply (TcpEffect.Cookie.advertisedOf route))
                hcap_ok hstart hlen
              cases b with
              | true => exact ⟨_, (eff _).mpr (.queued keyed slot endsOf syn dev small hsa hq unmapped)⟩
              | false => exact ⟨_, (eff _).mpr (.full keyed slot endsOf syn dev small hsa hq unmapped)⟩
      · obtain ⟨mss?, hc⟩ := cookie_of_total (mem := mem) s ends seg now
        cases mss? with
        | none => exact ⟨_, (eff _).mpr (.stray keyed slot endsOf syn hc)⟩
        | some mss => exact ⟨_, (eff _).mpr (.held keyed slot endsOf syn hc)⟩

end TcpLayerCookieTotal
