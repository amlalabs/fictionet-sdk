import DhcpEngine.Lemmas.Server.Grant.Dest
import DhcpEngine.Lemmas.Server.Params
import DhcpEngine.Lemmas.Server.TimerPick
import DhcpEngine.Lemmas.Server.Inform.Reply

section

/-! # The options of an offer or acknowledgement (`receive::grant_options`)

`grant_options_spec`: when `grant_options` succeeds, the draft holds the
message type and server identifier, the lease time and the chosen timers
(`lease_options_spec`), the client identifier and message, then the
parameters (`paramList`), and `usable` accepted the address under the
draft's mask. `gItems` are the options before the parameters; `gitems_codes`,
`gitems_nodup` and `gitems_none` say which codes they hold. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerDraft DhcpServerEncode DhcpServerReplyMsg DhcpServerChoice
    DhcpServerParams
  DhcpServerTimes DhcpServerComputed DhcpServerTimerPick DhcpServerChoose DhcpServerLease
  DhcpServerGrantDest

namespace DhcpServerGrantItems

/-- The options of an offer or acknowledgement before its parameters. -/
def gItems (answer : server.reply.Answer) (w : List U8) (lease : Duration) (t1 t2 : Option Duration)
    (r : server.request.Request) (j : List U8) : List (U8 × List U8) :=
  [(53#u8, [typeOctet answer]), (54#u8, w), (51#u8, durL lease)] ++ tItem 58#u8 t1 ++
    tItem 59#u8 t2 ++ closingItems r j answer

theorem gitems_codes (answer : server.reply.Answer) (w : List U8) (lease : Duration)
    (t1 t2 : Option Duration) (r : server.request.Request) (j : List U8) (x : U8 × List U8)
    (hx : x ∈ gItems answer w lease t1 t2 r j) :
    x.1 = 53#u8 ∨ x.1 = 54#u8 ∨ x.1 = 51#u8 ∨ x.1 = 58#u8 ∨ x.1 = 59#u8 ∨
      (x.1 = 61#u8 ∧ r.client_id.present = true) ∨ x.1 = 56#u8 := by
  have hx' : x.1 ∈ (gItems answer w lease t1 t2 r j).map Prod.fst := List.mem_map_of_mem hx
  unfold gItems closingItems tItem at hx'
  cases t1 <;> cases t2 <;> cases hp : r.client_id.present <;> simp [hp] at hx' ⊢ <;> tauto

theorem gitems_nodup (answer : server.reply.Answer) (w : List U8) (lease : Duration)
    (t1 t2 : Option Duration) (r : server.request.Request) (j : List U8) :
    ((gItems answer w lease t1 t2 r j).map Prod.fst).Nodup := by
  unfold gItems closingItems tItem
  cases t1 <;> cases t2 <;> cases r.client_id.present <;>
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      Bool.false_eq_true, ↓reduceIte] <;> decide

theorem gitems_none (answer : server.reply.Answer) (w : List U8) (lease : Duration)
    (t1 t2 : Option Duration) (r : server.request.Request) (j : List U8) (t : UInt8)
    (h : t ≠ 51 ∧ t ≠ 53 ∧ t ≠ 54 ∧ t ≠ 56 ∧ t ≠ 58 ∧ t ≠ 59 ∧ t ≠ 61) :
    optsOf (gItems answer w lease t1 t2 r j) t = none := by
  apply optsOf_none
  intro x hx hxt
  obtain ⟨h51, h53, h54, ⟨h56, h58, h59, h61⟩⟩ := h
  rcases gitems_codes answer w lease t1 t2 r j x hx with e | e | e | e | e | ⟨e, -⟩ | e <;>
    rw [e] at hxt <;> exact absurd hxt.symm (by assumption)

/-- `grant_options`: the options of an offer or acknowledgement. -/
theorem grant_options_spec {ctx m net binding} (h : CtxSel ctx m net binding)
    (d : server.select.Draft) (hd : DraftOk d) (answer : server.reply.Answer)
    (gr : server.receive.Grant) (hl : gr.lease ≠ .Seconds 0#u32)
    (hp1 : WireOpt (ctx.config.pools.val[ctx.pool.val]'h.pool).renewal_time)
    (hp2 : WireOpt (ctx.config.pools.val[ctx.pool.val]'h.pool).rebinding_time) :
    ∃ b d', server.receive.grant_options d ctx answer gr = ok (b, d') ∧
      DraftOk d' ∧
      (b = true → ∃ w tm a1 b1 o,
        octs w = DhcpHostDefaults.wordBytes
            (ip (ctx.config.pools.val[ctx.pool.val]'h.pool).server_address) ∧
        LeaseOk ctx.config binding net m gr.lease tm a1 b1 ∧
        itemsOf d' = itemsOf d ++ gItems answer w gr.lease tm.t1 tm.t2 ctx.request ctx.joined.val ++
          paramList ctx 1 ∧
        server.receive.draft_mask d' = ok o ∧ usable gr.address o = ok true) := by
  unfold server.receive.grant_options
  rw [DhcpEncode.slice_idx _ _ h.pool, bind_ok]
  obtain ⟨b1, d1, hc1, ⟨hd1, hi1, -⟩⟩ := controls_spec d answer
      (ctx.config.pools.val[ctx.pool.val]'h.pool).server_address hd
  rw [DhcpServerEffect.bind_pair _ b1 d1 _ hc1]
  cases b1
  · exact ⟨false, d1, rfl, ⟨hd1, fun h => by cases h⟩⟩
  obtain ⟨w, hw, hi1⟩ := hi1 rfl
  simp only [↓reduceIte]
  obtain ⟨b2, d2, hc2, ⟨hd2, hi2⟩⟩ := lease_options_spec h d1 hd1 gr.lease _ hl hp1 hp2
  rw [DhcpServerEffect.bind_pair _ b2 d2 _ hc2]
  cases b2
  · exact ⟨false, d2, rfl, ⟨hd2, fun h => by cases h⟩⟩
  obtain ⟨tm, a1, bb1, ⟨hok, hi2⟩⟩ := hi2 rfl
  simp only [↓reduceIte]
  obtain ⟨b3, d3, hc3, ⟨hd3, hi3, -⟩⟩ := closing_spec d2 ctx.request ctx.joined answer hd2
      h.req.clientIdIn
  rw [DhcpServerEffect.bind_pair _ b3 d3 _ hc3]
  cases b3
  · exact ⟨false, d3, rfl, ⟨hd3, fun h => by cases h⟩⟩
  simp only [↓reduceIte]
  have hi3 := hi3 rfl
  obtain ⟨b4, d4, hc4, ⟨hd4, hi4, -⟩⟩ := parameters_spec h d3 hd3
  rw [DhcpServerEffect.bind_pair _ b4 d4 _ hc4]
  cases b4
  · exact ⟨false, d4, rfl, ⟨hd4, fun h => by cases h⟩⟩
  simp only [↓reduceIte]
  have hi4 := hi4 rfl
  obtain ⟨o, ho, -, -⟩ := draft_mask_spec d4 hd4
  rw [ho, bind_ok]
  rw [DhcpEngineValues.usable_spec, bind_ok]
  refine ⟨_, d4, rfl, ⟨hd4, fun hu => ⟨w, tm, a1, ⟨bb1, o, hw, ⟨hok, ?_, ho, ?_⟩⟩⟩⟩⟩
  · rw [hi4, hi3, hi2, hi1]
    simp [gItems]
  · rw [DhcpEngineValues.usable_spec, hu]

end DhcpServerGrantItems

end
