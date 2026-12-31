import DhcpEngine.Lemmas.Server.TimersR
import DhcpEngine.Lemmas.Server.Grant.Options


section

/-! # `grant`: the DHCPOFFER and the DHCPACK to a DHCPREQUEST

`grant_spec`: a reply `grant` returns meets `ServerReplyOk` over the
client's binding, carries the address and the lease, and the parameters it
returns record every configuration parameter it carries. It needs the
binding's parameters to hold configuration codes only, and a lease other
than `Seconds 0xffffffff`, which the wire reads as infinity. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerDraft DhcpServerEncode DhcpServerReplyMsg DhcpServerReplyCfg
  DhcpServerChoice DhcpServerParams DhcpServerInformFacts DhcpServerStep DhcpServerNak
  DhcpServerTimes DhcpServerComputed DhcpServerTimerPick DhcpServerChoose DhcpServerLease
  DhcpServerGrantDest DhcpServerGrantItems DhcpServerGrantMax DhcpServerGrantWant
  DhcpServerRecorded

namespace DhcpServerGrant

/-- The selection an offer or acknowledgement is made from: the client's binding. -/
theorem sel_of_grant {c p k r j m rx out} {prm : server.Params} {B : Option Dhcp.Binding}
    (hp : ReplyPremises c p k r j m rx out)
    (hbind : ∀ code, (B.bind fun b => b.params code) = paramsOf prm code)
    (hcount : prm.count.val ≤ 154)
    (hstored : ∀ e ∈ prm.entries.val.take prm.count.val, e.start.val + e.length.val ≤ 308) :
    Sel c p k r j prm m (Dhcp.netOf m rx) B where
  cfg := hp.sound
  pool := hp.pool
  net := by
    show subnetOf c.pools.val (Dhcp.netOf m rx) = _
    simp [subnetOf, hp.poolOf, List.getElem?_eq_getElem hp.pool]
  key := hp.key
  keyLen := hp.keyLen
  req := hp.req
  requests := hp.requests
  bind := hbind
  count := hcount
  stored := hstored

/-- `ServerSendMust` of an offer or acknowledgement, from its fields. -/
theorem send_must (self : Dhcp.IPv4 → Prop) (s : Dhcp.ServerSend) (mm m : Dhcp.Message)
    (hs : s = .offer m ∨ s = .ackRequest m) (htype : m.msgType = some s.reqType)
    (hop : mm.op = .bootReply) (hht : mm.htype = m.htype) (hhl : mm.hlen = m.hlen)
    (hho : mm.hops = 0) (hxid : mm.xid = m.xid) (hse : mm.secs = 0)
    (hci : s = .offer m → mm.ciaddr = 0) (hci2 : s = .ackRequest m → mm.ciaddr = m.ciaddr)
    (hyi : s = .ackRequest m → m.requestAddr = some mm.yiaddr)
    (hres : mm.reservedFlags = 0) (hbr : mm.broadcast = m.broadcast)
    (hgi : mm.giaddr = m.giaddr) (hch : mm.chaddr = m.chaddr) (hmt : mm.msgType = some s.type)
    (hmust : ∀ c, (Dhcp.serverOptionRule s c).mustHold (mm.has c))
    (hcid : ∀ id, m.opts 61 = some id → mm.opts 61 = some id)
    (hsid : ∃ a, mm.serverId = some a ∧ self a) (h51 : (mm.durationOpt 51).isSome = true) :
    Dhcp.ServerSendMust self s mm := by
  rcases hs with rfl | rfl
  · exact ⟨htype, hop, hht, ⟨hhl, hho, hxid, ⟨hse, hci rfl, trivial,
      ⟨Or.inl hres, by simp [Dhcp.ServerSend.req, hbr], hgi,
        ⟨hch, hmt, hmust, ⟨hcid, hsid, h51⟩⟩⟩⟩⟩⟩
  · exact ⟨htype, hop, hht, ⟨hhl, hho, hxid, ⟨hse, Or.inl (hci2 rfl), hyi rfl,
      ⟨Or.inl hres, by simp [Dhcp.ServerSend.req, hbr], hgi,
        ⟨hch, hmt, hmust, ⟨hcid, hsid, h51⟩⟩⟩⟩⟩⟩

/-- A binding's parameters a server keeps: configuration codes, each value
one option. -/
theorem binding_facts (prm : server.Params) (B : Option Dhcp.Binding)
    (hbind : ∀ code, (B.bind fun b => b.params code) = paramsOf prm code)
    (hcodes : ∀ e ∈ prm.entries.val.take prm.count.val, Dhcp.isConfigParam (oct e.code) = true) :
    (∀ t, (B.bind (fun b => b.params t)).isSome = true → Dhcp.isConfigParam t = true) ∧
      (∀ t v, B.bind (fun b => b.params t) = some v → v.length ≤ 255) := by
  refine ⟨fun t ht => ?_, fun t v hv => ?_⟩
  · rw [hbind] at ht
    unfold paramsOf at ht
    rw [Option.isSome_map] at ht
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp ht
    have hc := List.find?_some he
    simp only [beq_iff_eq] at hc
    rw [← hc]
    exact hcodes e (List.mem_of_find?_eq_some he)
  · rw [hbind] at hv
    unfold paramsOf at hv
    obtain ⟨e, -, rfl⟩ := Option.map_eq_some_iff.mp hv
    have := e.length.hBounds
    simp only [UScalarTy.numBits] at this
    simp [octs]
    omega

end DhcpServerGrant

end

section

/-! # `grant` meets `ServerReplyOk`

`grant_spec`: `GrantContract`'s conclusion, from its premises, among them
that the binding's parameters hold configuration codes only (`hcodes`) and
that the lease is not `Seconds 0xffffffff` (`hwire`). `grant_contract`:
`GrantContract`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerDraft DhcpServerEncode DhcpServerReplyMsg DhcpServerReplyCfg
  DhcpServerChoice DhcpServerParams DhcpServerInformFacts DhcpServerStep DhcpServerNak
  DhcpServerTimes DhcpServerComputed DhcpServerTimerPick DhcpServerChoose DhcpServerLease
  DhcpServerGrantDest DhcpServerGrantItems DhcpServerGrantMax DhcpServerGrantWant
  DhcpServerRecorded DhcpServerGrant DhcpServerInformReply

namespace DhcpServerGrantReply

theorem oct51 : oct 51#u8 = 51 := rfl
theorem oct58 : oct 58#u8 = 58 := rfl
theorem oct59 : oct 59#u8 = 59 := rfl
theorem oct1 : oct 1#u8 = 1 := rfl

/-- A timer option of the reply. -/
theorem timer_opt (l : List (U8 × List U8)) (code : U8) (t : Option Duration)
    (hl : ∀ x ∈ l, x.1 ≠ code) (pre : List (U8 × List U8)) (hpre : ∀ x ∈ pre, x.1 ≠ code) :
    optsOf (pre ++ (tItem code t ++ l)) (oct code) = t.map durBytes := by
  rw [optsOf_append, optsOf_append,
    optsOf_none pre _ (fun x hx he => hpre x hx (oct_inj he)), Option.none_or]
  cases t with
  | none =>
    simp only [tItem, Option.map_none]
    rw [optsOf_nil, Option.none_or, optsOf_none l _ (fun x hx he => hl x hx (oct_inj he))]
  | some v =>
    simp only [tItem, Option.map_some]
    rw [optsOf_cons, ite_eq_left rfl, Option.some_or]
    obtain ⟨-, -, -, hv⟩ := durL_spec v
    rw [hv]

theorem octs_durL (v : Duration) : octs (durL v) = durBytes v := by
  obtain ⟨_, _, _, h⟩ := durL_spec v
  exact h

theorem octs_one (x : U8) : octs [x] = [oct x] := rfl

/-- Control and timer option lookups in `gItems`. -/
structure GrantOpts (answer : server.reply.Answer) (w : List U8) (lease : Duration)
    (t1 t2 : Option Duration) (r : server.request.Request) (j : List U8) : Prop where
  opt53 : optsOf (gItems answer w lease t1 t2 r j) 53 = some [oct (typeOctet answer)]
  opt54 : optsOf (gItems answer w lease t1 t2 r j) 54 = some (octs w)
  opt51 : optsOf (gItems answer w lease t1 t2 r j) 51 = some (durBytes lease)
  opt58 : optsOf (gItems answer w lease t1 t2 r j) 58 = t1.map durBytes
  opt59 : optsOf (gItems answer w lease t1 t2 r j) 59 = t2.map durBytes
  opt61 : optsOf (gItems answer w lease t1 t2 r j) 61 = (if r.client_id.present = true then
    some (octs (DhcpServerStep.valueOf j r.client_id)) else none)

/-- The options before the parameters, looked up. -/
theorem gopts (answer : server.reply.Answer) (w : List U8) (lease : Duration)
    (t1 t2 : Option Duration) (r : server.request.Request) (j : List U8) :
    GrantOpts answer w lease t1 t2 r j := by
  cases t1 <;> cases t2 <;> cases hp : r.client_id.present <;>
    constructor <;>
      simp [gItems, tItem, closingItems, optsOf_cons, optsOf_nil, oct53, oct54,
        oct51, oct58, oct59, oct56, oct61, octs_durL, hp, octs_one]

/-- What an option before the parameters is. -/
theorem mem_gitems (answer : server.reply.Answer) (w : List U8) (lease : Duration)
    (t1 t2 : Option Duration) (r : server.request.Request) (j : List U8) (x : U8 × List U8)
    (hx : x ∈ gItems answer w lease t1 t2 r j) :
    x = (53#u8, [typeOctet answer]) ∨ x = (54#u8, w) ∨ x = (51#u8, durL lease) ∨
      (∃ v, t1 = some v ∧ x = (58#u8, durL v)) ∨ (∃ v, t2 = some v ∧ x = (59#u8, durL v)) ∨
      (r.client_id.present = true ∧
        x = (61#u8, DhcpServerStep.valueOf j r.client_id)) ∨
      x = (56#u8, msgText answer) := by
  simp only [gItems, closingItems, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    at hx
  rcases hx with (((h | h | h) | h) | h) | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · cases t1 with
    | none => simp [tItem] at h
    | some v => simp only [tItem, List.mem_cons, List.not_mem_nil, or_false] at h
                exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, rfl, h⟩)))
  · cases t2 with
    | none => simp [tItem] at h
    | some v => simp only [tItem, List.mem_cons, List.not_mem_nil, or_false] at h
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, rfl, h⟩))))
  · cases hp : r.client_id.present
    · simp [hp] at h
    · simp only [hp, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))

/-- The reply an answer sends. -/
def sendOf : server.reply.Answer → Dhcp.Message → Dhcp.ServerSend
  | .Offer, m => .offer m
  | _, m => .ackRequest m

/-- The reply `grant` builds: `GrantContract`'s conclusion. -/
theorem grant_spec (ctx : server.select.Context) (m : Dhcp.Message)
    (rx : Dhcp.IPv4) (db : Dhcp.ServerDb) (answer : server.reply.Answer) (address : U32)
    (lease : Duration) (out : Slice U8) (len : Usize) (dest : server.Dest) (params : server.Params)
    (out' : Slice U8) (hp : ReplyPremises ctx.config ctx.pool ctx.key ctx.request ctx.joined m rx
        out)
    (hbind : ∀ code, ((db.binding ((specCfg ctx.config).key m rx)).bind fun b => b.params code) =
      paramsOf ctx.binding code)
    (hcount : ctx.binding.count.val ≤ 154)
    (hstored : ∀ e ∈ ctx.binding.entries.val.take ctx.binding.count.val, e.start.val + e.length.val
        ≤ 308)
    (hcodes : ∀ e ∈ ctx.binding.entries.val.take ctx.binding.count.val, Dhcp.isConfigParam
        (oct e.code) = true)
    (hl0 : lease ≠ .Seconds 0#u32) (hwire : lease ≠ .Seconds 4294967295#u32)
    (hans : (answer = .Offer ∧ m.msgType = some .discover) ∨
      (answer = .Ack ∧ m.msgType = some .request ∧ m.requestAddr = some (ip address)))
    (h : server.receive.grant ctx answer address lease out =
      ok (some (len, dest, params), out')) :
    GrantFacts ctx.config m rx db answer address lease out len dest params out' := by
  let b := octs (out'.val.take len.val)
  generalize hsd : sendOf answer m = s
  have hfacts : (answer = .Offer ∧ s = .offer m ∧ m.msgType = some .discover) ∨
      (answer = .Ack ∧ s = .ackRequest m ∧ m.msgType = some .request ∧
        m.requestAddr = some (ip address)) := by
    rcases hans with ⟨rfl, h1⟩ | ⟨rfl, h1, h2⟩
    · exact Or.inl ⟨rfl, hsd.symm, h1⟩
    · exact Or.inr ⟨rfl, hsd.symm, h1, h2⟩
  have hs : s = .offer m ∨ s = .ackRequest m := by
    rcases hfacts with ⟨-, h1, -⟩ | ⟨-, h1, -⟩
    · exact Or.inl h1
    · exact Or.inr h1
  have hans' : answer = .Offer ∨ answer = .Ack := by
    rcases hfacts with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Or.inl h1
    · exact Or.inr h1
  have hsreq : s.req = m := by rcases hs with rfl | rfl <;> rfl
  have hnak : isNak answer = false := by rcases hans' with rfl | rfl <;> rfl
  have hnotnak : ∀ q, s ≠ .nak q := by
    intro q he; rcases hs with h1 | h1 <;> rw [h1] at he <;> cases he
  have hpool := hp.pool
  have hreq := hp.req
  generalize hB : db.binding ((specCfg ctx.config).key m rx) = B at hbind
  have hsel : CtxSel ctx m (Dhcp.netOf m rx) B := sel_of_grant hp hbind hcount hstored
  have hcfg := hsel.cfg
  obtain ⟨hBc, hBl⟩ := binding_facts ctx.binding B hbind hcodes
  have hmem : ctx.config.pools.val[ctx.pool.val]'hpool ∈ ctx.config.pools.val := List.getElem_mem
      hpool
  have hpoolOf : poolAt ctx.config.pools.val (Dhcp.netOf m rx) = some
      (ctx.config.pools.val[ctx.pool.val]'hpool) := by
    rw [hp.poolOf, List.getElem?_eq_getElem hpool]
  have hpo := (hp.sound.pool hpool)
  have hp1 : WireOpt (ctx.config.pools.val[ctx.pool.val]'hpool).renewal_time := by
    intro d hd
    cases d with
    | Seconds n => exact hpo.renewal n hd
    | Infinity => trivial
  have hp2 : WireOpt (ctx.config.pools.val[ctx.pool.val]'hpool).rebinding_time := by
    intro d hd
    cases d with
    | Seconds n => exact hpo.rebinding n hd
    | Infinity => trivial
  have hlw : Wire lease := by
    cases lease with
    | Infinity => trivial
    | Seconds n =>
      show n.val < 4294967295
      have := DhcpEngineValues.u32_lt n
      have hne : n.val ≠ 4294967295 := fun he => hwire (by
        congr 1; exact UScalar.eq_of_val_eq (by rw [he]; rfl))
      omega
  -- the draft
  unfold server.receive.grant at h
  obtain ⟨d0, hd0, hok0, hi0⟩ := new_spec
  rw [hd0, bind_ok] at h
  -- the grant the code builds
  generalize hG : server.receive.grant_options d0 ctx answer _ = G at h
  obtain ⟨gr, hG, hga, hgl⟩ : ∃ gr : server.receive.Grant,
      server.receive.grant_options d0 ctx answer gr = G ∧ gr.address = address ∧
        gr.lease = lease := ⟨_, hG, rfl, rfl⟩
  subst hG
  obtain ⟨bg, d4, hgo, ⟨hd4, hgi⟩⟩ := grant_options_spec hsel d0 hok0 answer gr
    (by rw [hgl]; exact hl0) hp1 hp2
  rw [DhcpServerEffect.bind_pair _ bg d4 _ hgo] at h
  cases bg
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨w, tm, a1, ⟨b1, o, hw, ⟨hlok, hitems, hmask, husable⟩⟩⟩ := hgi rfl
  rw [hgl] at hlok hitems
  rw [hga] at husable
  rw [hi0, List.nil_append] at hitems
  generalize hT1 : tm.t1 = T1 at hitems
  generalize hT2 : tm.t2 = T2 at hitems
  -- the codes
  have hparam_sel : ∀ x ∈ paramList ctx 1, selected x.1 = true :=
    fun x hx => (paramList_mem ctx _ 1 rfl x hx).2.2.1
  have hall : ((gItems answer w lease T1 T2 ctx.request ctx.joined.val ++ paramList ctx 1).map
      Prod.fst).Nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨gitems_nodup answer w lease T1 T2 ctx.request ctx.joined.val, paramList_nodup ctx _ 1
        rfl, ?_⟩
    intro a ha b' hb hab
    subst hab
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hb
    have hr := selected_range _ (hparam_sel y hy)
    rw [hyx] at hr
    rcases gitems_codes answer w lease T1 T2 ctx.request ctx.joined.val x hx with e | e | e | e | e
        | ⟨e, -⟩ | e <;>
      rw [e] at hr <;> simp at hr
  have hnd : ((itemsOf d4).map Prod.fst).Nodup := by rw [hitems]; exact hall
  -- the recorded parameters
  obtain ⟨P0, hP0, h⟩ := DhcpEncode.bind_eq_ok h
  cases P0 with
  | none => simp at h
  | some P =>
  dsimp only at h
  have hlen : ∀ x ∈ itemsOf d4, Dhcp.isConfigParam (oct x.1) = true → x.2.length ≤ 255 := by
    intro x hx hc
    rw [hitems] at hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases mem_gitems answer w lease T1 T2 ctx.request ctx.joined.val x hx with e | e | e |
        ⟨v, -, e⟩ | ⟨v, -, e⟩ |
          ⟨-, e⟩ | e <;> subst e
      · exact absurd hc (by dsimp only; decide)
      · exact absurd hc (by dsimp only; decide)
      · exact absurd hc (by dsimp only; decide)
      · simp [durL_length]
      · simp [durL_length]
      · exact absurd hc (by dsimp only; decide)
      · exact absurd hc (by dsimp only; decide)
    · have hm := paramList_mem ctx _ 1 rfl x hx
      obtain ⟨pk, hpk, -, hpb⟩ := choice_spec hsel x.1
      rw [pickOf_eq _ _ pk hpk] at hm
      obtain ⟨_, _, _, hmp⟩ := hm
      rw [hmp, Option.map_some] at hpb
      have := want_len ctx.config hcfg B (Dhcp.netOf m rx) m hBl (oct x.1) (octs x.2) hpb.symm
      simpa [octs] using this
  obtain ⟨hPc, hPe, hPi⟩ := recorded_spec d4 hd4 hlen P hP0
  -- the encoding
  obtain ⟨fx, hfx, hfxs⟩ := fixed_spec ctx.config ctx.request answer address
  rw [hfx, bind_ok] at h
  obtain ⟨⟨eo, d5, out1⟩, henc, h⟩ := DhcpEncode.bind_eq_ok h
  cases eo with
  | none =>
    change ok (none, out1) = ok (some (len, dest, params), out') at h
    simp at h
  | some n =>
  change Std.bind (Slice.index_usize ctx.config.pools ctx.pool) (fun p1 => Std.bind
      (server.reply.destination ctx.config ctx.request answer address p1.server_address)
      (fun d => ok (some (n, d, P), out1))) = ok (some (len, dest, params), out') at h
  rw [DhcpEncode.slice_idx _ _ hpool, bind_ok] at h
  have henc_spec :=
    encode_spec ctx.config ctx.request ctx.joined answer fx d4 out n d5 out1
      hp.sound hd4 hnd hp.room hreq.prlIn hfxs.overload henc
  have hn548 := henc_spec.len_le_548
  have hnle := henc_spec.len_le_out
  have hconf := henc_spec.conforms
  have hbo := henc_spec.bytes_order
  have hlen548 := henc_spec.out_len
  have hhf :=
    header_facts ctx.config ctx.request answer address fx m hreq (snameOf ctx.config answer)
        (fileOf ctx.config answer) (itemsOf d4) hfxs
  have hop := hhf.op
  have hht := hhf.htype
  have hhl := hhf.hlen
  have hho := hhf.hops
  have hxid := hhf.xid
  have hse := hhf.secs
  have hgi := hhf.giaddr
  have hch := hhf.chaddr
  have hres := hhf.reserved_flags
  have hyi := hhf.yiaddr
  have hci' := hhf.ciaddr
  have hbr := hhf.broadcast
  obtain ⟨dst, hdst, hsrc, hrdo⟩ := destination_spec ctx.config ctx.request answer address
    (ctx.config.pools.val[ctx.pool.val]'hpool).server_address m
    (replyMsg fx (snameOf ctx.config answer) (fileOf ctx.config answer) (itemsOf d4)) s hreq hs
        hans' hyi
  rw [hdst, bind_ok] at h
  simp only [Result.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
  -- the message
  generalize hmm : replyMsg fx (snameOf ctx.config answer) (fileOf ctx.config answer) (itemsOf d4) =
      mm at *
  have hmsg : msgOf b = mm := msgOf_of_conforms b mm hconf
  have hopts : mm.opts = optsOf (gItems answer w lease T1 T2 ctx.request ctx.joined.val ++ paramList
      ctx 1) := by
    rw [← hmm, ← hitems]; rfl
  have hparam_range : ∀ x ∈ paramList ctx 1, x.1.val < 50 ∨ 61 < x.1.val :=
    fun x hx => (selected_range _ (hparam_sel x hx)).2.2
  have hG : ∀ t : UInt8, 50 ≤ t.toNat → t.toNat ≤ 61 →
      mm.opts t = optsOf (gItems answer w lease T1 T2 ctx.request ctx.joined.val) t := by
    intro t h1 h2
    rw [hopts, optsOf_append, optsOf_none (paramList ctx 1) t (fun x hx he => by
      have := hparam_range x hx
      have hv : t.toNat = x.1.val := by rw [← he]; rfl
      omega), Option.or_none]
  have hgo := gopts answer w lease T1 T2 ctx.request ctx.joined.val
  have h53 : mm.opts 53 = some [oct (typeOctet answer)] := by rw
      [hG 53 (by decide) (by decide), hgo.opt53]
  have h54 : mm.opts 54 = some (octs w) := by rw [hG 54 (by decide) (by decide), hgo.opt54]
  have h51 : mm.opts 51 = some (durBytes lease) := by rw [hG 51 (by decide) (by decide), hgo.opt51]
  have h58 : mm.opts 58 = T1.map durBytes := by rw [hG 58 (by decide) (by decide), hgo.opt58]
  have h59 : mm.opts 59 = T2.map durBytes := by rw [hG 59 (by decide) (by decide), hgo.opt59]
  have h61 : mm.opts 61 = (if ctx.request.client_id.present = true then
      some (octs (DhcpServerStep.valueOf ctx.joined.val ctx.request.client_id)) else none) := by
    rw [hG 61 (by decide) (by decide), hgo.opt61]
  have hd51 : mm.durationOpt 51 = some (durOf lease) := durOpt_of mm 51 lease rfl h51 hlw
  obtain ⟨⟨t1, ht1s, hta⟩, ⟨t2, ht2s, htb⟩, hco⟩ := hlok
  have hu1 : Adm a1 T1 := hT1 ▸ hco.adm1
  have hu2 : Adm b1 T2 := hT2 ▸ hco.adm2
  have hd58 : mm.durationOpt 58 = T1.map durOf :=
    DhcpServerGrantParams.dur_alt mm 58 a1 T1 rfl hta.wire hu1 h58
  have hd59 : mm.durationOpt 59 = T2.map durOf :=
    DhcpServerGrantParams.dur_alt mm 59 b1 T2 rfl htb.wire hu2 h59
  have htimes : Dhcp.ServerTimesMust mm := by
    refine (times_iff mm lease T1 T2 hd51 hd58 hd59).2 ?_
    rw [← hT1, ← hT2]
    exact hco.fit
  -- the chosen values
  have hrest : ∀ t : UInt8, t ≠ 58 → t ≠ 59 → Dhcp.isConfigParam t = true →
      mm.opts t = wantOf ctx.config B (Dhcp.netOf m rx) m t := by
    intro t h58n h59n hct
    have hr := isConfigParam_range t hct (fun he => h58n (by
      rw [ofNat_toNat t 58 he (by omega)]; rfl)) (fun he => h59n (by
      rw [ofNat_toNat t 59 he (by omega)]; rfl))
    have hne : t ≠ 51 ∧ t ≠ 53 ∧ t ≠ 54 ∧ t ≠ 56 ∧ t ≠ 58 ∧ t ≠ 59 ∧ t ≠ 61 := by
      refine ⟨?_, ?_, ?_, ⟨?_, h58n, h59n, ?_⟩⟩ <;> intro he <;> subst he <;> simp at hr
    rw [hopts, optsOf_append, gitems_none answer w lease T1 T2 ctx.request ctx.joined.val t hne,
        Option.none_or,
      params_opts_all]
    have hs : selected (DhcpRead.toW t) = true := by
      simp only [selected, Bool.and_eq_true, bne_iff_ne, ne_eq]
      refine ⟨⟨hct, fun he => h58n ?_⟩, fun he => h59n ?_⟩
      · have := congrArg oct he; exact this
      · have := congrArg oct he; exact this
    rw [ite_eq_left hs]
    obtain ⟨pk, hpk, -, hpb⟩ := choice_spec hsel (DhcpRead.toW t)
    rw [pickOf_eq _ _ pk hpk]
    exact hpb
  have hpm : Dhcp.ServerParamsMust (selfOf ctx.config) (wantOf ctx.config B (Dhcp.netOf m rx) m) s
      mm := by
    refine params_must (selfOf ctx.config) _ s ?_ mm lease a1 b1 T1 T2 t1 t2
      (fun t ht => want_cfg ctx.config hcfg B _ m hBc t ht) hrest h58 h59
      (by rw [hsreq]; exact hta) (by rw [hsreq]; exact htb) hu1 hu2 hd51
      (by rw [← hT1, ← hT2]; exact hco.best)
    rcases hs with h1 | h1
    · exact Or.inl ⟨m, h1⟩
    · exact Or.inr ⟨m, h1⟩
  -- the message type, server identifier, route and size
  have hsid : mm.serverId = some (ip (ctx.config.pools.val[ctx.pool.val]'hpool).server_address) :=
    serverId_of mm w _ h54 hw
  have hmt : mm.msgType = some s.type := msgType_of mm (typeOctet answer) s.type h53 (by
    rcases hfacts with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> rfl)
  have hbl : b.length = n.val := by
    show (octs (out1.val.take n.val)).length = n.val
    simp [octs]; omega
  obtain ⟨hdsize, hsize, hsrc', hreach⟩ := common_facts ctx.config _ hmem m rx hpoolOf hreq.maxSize
      dst hsrc b
    (by omega) mm hsid
  -- the address
  obtain ⟨o', ho', hn', hs'⟩ := draft_mask_spec d4 hd4
  rw [hmask, Result.ok.injEq] at ho'
  have hopt : ∀ t, optsOf (itemsOf d4) t = mm.opts t := by intro t; rw [hopts, hitems]
  have haddr : Dhcp.ServerAddressMust s mm := by
    have := address_must b mm hconf address o hyi
      (fun h1 => by rw [← hopt] at h1; rw [ho']; exact hn' h1)
      (fun v hv hl => by rw [← hopt] at hv; rw [ho']; exact hs' v hv hl) husable
    rcases hs with rfl | rfl <;> exact this
  -- the option rules
  have hpres : m.has 61 = ctx.request.client_id.present := by
    simp only [Dhcp.Message.has, hreq.clientId, octetsOf]
    cases ctx.request.client_id.present <;> rfl
  have hin : ∀ x ∈ gItems answer w lease T1 T2 ctx.request ctx.joined.val ++ paramList ctx 1,
      oct x.1 ∈ (gItems answer w lease T1 T2 ctx.request ctx.joined.val ++ paramList ctx 1).map
        (fun q => oct q.1) := fun x hx => List.mem_map.mpr ⟨x, hx, rfl⟩
  have hmust : ∀ t, (Dhcp.serverOptionRule s t).mustHold (mm.has t) := by
    apply mustHold_all s mm _ (has_iff mm _ hopts)
    · intro t ht
      rcases rule_must s t ht with e | e | e | ⟨e, e61⟩
      · rw [ofNat_toNat t 51 e (by omega)]
        exact hin (51#u8, durL lease) (List.mem_append_left _ (by simp [gItems]))
      · rw [ofNat_toNat t 53 e (by omega)]
        exact hin (53#u8, [typeOctet answer]) (List.mem_append_left _ (by simp [gItems]))
      · rw [ofNat_toNat t 54 e (by omega)]
        exact hin (54#u8, w) (List.mem_append_left _ (by simp [gItems]))
      · rw [ofNat_toNat t 61 e (by omega)]
        rw [hsreq, hpres] at e61
        exact hin (61#u8, DhcpServerStep.valueOf ctx.joined.val ctx.request.client_id)
          (List.mem_append_left _ (by simp [gItems, closingItems, e61]))
    · intro t ht
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
      rcases List.mem_append.mp hx with hx | hx
      · rcases mem_gitems answer w lease T1 T2 ctx.request ctx.joined.val x hx with e | e | e |
          ⟨v, -, e⟩ | ⟨v, -, e⟩ |
            ⟨e61, e⟩ | e <;> subst e <;> dsimp only
        · rcases hs with rfl | rfl <;> simp [Dhcp.serverOptionRule, oct53]
        · rcases hs with rfl | rfl <;> simp [Dhcp.serverOptionRule, oct54]
        · rcases hs with rfl | rfl <;> simp [Dhcp.serverOptionRule, oct51]
        · rcases hs with rfl | rfl <;> simp [Dhcp.serverOptionRule, oct58]
        · rcases hs with rfl | rfl <;> simp [Dhcp.serverOptionRule, oct59]
        · have h61 : s.req.has 61 = true := by rw [hsreq, hpres, e61]
          rcases hs with rfl | rfl <;> simp [Dhcp.serverOptionRule, oct61, h61]
        · rcases hs with rfl | rfl <;> simp [Dhcp.serverOptionRule, oct56]
      · rw [rule_config s hnotnak (oct x.1) (hparam_range x hx)]
        simp
  have hcid : ∀ id, s.req.opts 61 = some id → mm.opts 61 = some id := by
    intro id hid
    rw [hsreq, hreq.clientId] at hid
    unfold octetsOf at hid
    rw [h61]
    split at hid
    · rename_i hpr
      rw [ite_eq_left hpr]; exact hid
    · cases hid
  have hsend : Dhcp.ServerSendMust (selfOf ctx.config) s mm := by
    refine send_must (selfOf ctx.config) s mm m hs ?_ hop hht hhl hho hxid hse ?_ ?_ ?_ hres ?_ hgi
        hch hmt
      hmust (by rw [← hsreq]; exact hcid) ⟨_, hsid, ⟨_, hmem, rfl⟩⟩ (by rw [hd51]; rfl)
    · rcases hfacts with ⟨-, rfl, h1⟩ | ⟨-, rfl, h1, -⟩ <;> exact h1
    · intro he
      rw [hci']
      rcases hfacts with ⟨rfl, -⟩ | ⟨-, h1, -⟩
      · rfl
      · rw [h1] at he; cases he
    · intro he
      rw [hci']
      rcases hfacts with ⟨-, h1, -⟩ | ⟨rfl, -⟩
      · rw [h1] at he; cases he
      · rfl
    · intro he
      rcases hfacts with ⟨-, h1, -⟩ | ⟨-, -, -, h2⟩
      · rw [h1] at he; cases he
      · rw [h2, hyi]
    · rw [hbr, hnak]
      cases m.broadcast <;> simp
  -- the reply
  have hfacts_s : ReplyFacts ctx.config rx db m s n dst out1 := by
    refine ⟨hnle, by rw [hmsg, hmt], ?_⟩
    unfold Dhcp.ServerReplyOk
    rw [hmsg]
    have hbt := hbo s (by rw [hsreq]; exact prl_of hreq) (by rw [hsreq]; exact hreq.maxSize)
    rcases hs with rfl | rfl <;>
    · dsimp only
      rw [hB]
      exact ⟨⟨wantOf ctx.config B (Dhcp.netOf m rx) m, fun t => wantOf_choices ctx.config B _ m t,
        hconf, ⟨hsend, htimes, hpm, ⟨hbt.1, hbt.2, haddr⟩⟩⟩, hrdo, hdsize, ⟨hsize, hsrc', hreach⟩⟩
  have htr_s : ∀ want, (specCfg ctx.config).SelectOk (db.binding ((specCfg ctx.config).key m rx))
      (Dhcp.netOf m rx) m want →
      Dhcp.TimersReturned (selfOf ctx.config) want s (msgOf (octs (out1.val.take n.val))) := by
    intro want hw
    rw [hB] at hw
    have hweq := DhcpServerTimersR.want_eq ctx.config B _ m want hw
    subst hweq
    rw [hmsg]
    have hsx : (∃ q, s = .offer q) ∨ (∃ q, s = .ackRequest q) :=
      hs.imp (fun h => ⟨m, h⟩) (fun h => ⟨m, h⟩)
    exact DhcpServerTimersR.timers_returned (selfOf ctx.config) _ s hsx mm lease a1 b1 T1 T2 t1 t2
        h58 h59
      (by rw [hsreq]; exact hta) (by rw [hsreq]; exact htb) ht1s ht2s hu1 hu2 hd51
      (by rw [← hT1, ← hT2]; exact hco.best)
  refine {
    facts := by
      cases answer <;> (simp only [sendOf] at hsd; rw [← hsd] at hfacts_s; exact hfacts_s)
    yiaddr := by rw [hmsg]; exact hyi
    lease_dur := by rw [hmsg]; exact hd51
    params_of_msg := ?_
    msg_of_params := ?_
    count_le := hPc
    entries_ok := hPe
    codes_ok := stored_codes P (itemsOf d4) hPi
    has_56 := ?h56
    timers := by
      cases answer <;> (simp only [sendOf] at hsd; rw [← hsd] at htr_s; exact htr_s)
    out_len := hlen548
  }
  case h56 =>
    have h56 : mm.opts 56 = some (octs (msgText answer)) := by
      rw [hG 56 (by decide) (by decide), ← oct56]
      exact optsOf_unique _ 56#u8 _ (by simp [gItems, closingItems])
        (gitems_nodup answer w lease T1 T2 ctx.request ctx.joined.val)
    rw [hmsg]
    simp [Dhcp.Message.has, h56]
  · intro code v hc hv
    rw [hmsg] at hv
    rw [recorded_params P (itemsOf d4) hPi code hc, hopt, hv]
  · intro code v hc hv
    rw [hmsg, ← hv, recorded_params P (itemsOf d4) hPi code hc, hopt]

/-- `grant_spec` over the fields of a context the code built. -/
theorem grant_spec_of {ctx : server.select.Context} {c p k r j prm} (hx : CtxIs ctx c p k r j prm)
    (m : Dhcp.Message) (rx : Dhcp.IPv4) (db : Dhcp.ServerDb) (answer : server.reply.Answer)
    (address : U32) (lease : Duration) (out : Slice U8) (len : Usize) (dest : server.Dest)
    (params : server.Params) (out' : Slice U8)
    (h : server.receive.grant ctx answer address lease out =
      ok (some (len, dest, params), out'))
    (hp : ReplyPremises c p k r j m rx out)
    (hbind : ∀ code, ((db.binding ((specCfg c).key m rx)).bind fun b => b.params code) =
      paramsOf prm code)
    (hcount : prm.count.val ≤ 154)
    (hstored : ∀ e ∈ prm.entries.val.take prm.count.val, e.start.val + e.length.val ≤ 308)
    (hcodes : ∀ e ∈ prm.entries.val.take prm.count.val, Dhcp.isConfigParam (oct e.code) = true)
    (hl0 : lease ≠ .Seconds 0#u32) (hwire : lease ≠ .Seconds 4294967295#u32)
    (hans : (answer = .Offer ∧ m.msgType = some .discover) ∨
      (answer = .Ack ∧ m.msgType = some .request ∧ m.requestAddr = some (ip address))) :
    GrantFacts c m rx db answer address lease out len dest params out' := by
  cases hx
  subst_vars
  exact grant_spec ctx m rx db answer address lease out len dest params out' hp hbind hcount
    hstored hcodes hl0 hwire hans h

/-- `grant` meets its contract. -/
theorem grant_contract : GrantContract := fun ctx m rx db answer address lease out
    len dest params out' h hp hbind hcount hstored hcodes hl0 hwire hans =>
  grant_spec ctx m rx db answer address lease out len dest params out' hp hbind
    hcount hstored hcodes hl0 hwire hans h

end DhcpServerGrantReply

end
