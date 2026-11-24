section RulesF
variable (s t i x : T)

open D PT in
def pfRulesF : List F := [
  -- otBvLt
  fEx fun d => fEx fun k => fEx fun u => fAnds [fIsF x (otP (pv d) (bvP (pv k)) (pv u) (bvP (pv k))), fLtF k d],
  -- otBvGt
  fEx fun d => fEx fun k => fEx fun u => fAnds [fIsF x (otP (pv d) (bvP (pv k)) (pv u) (bvP (pv k))), fLtF d k],
  -- otBvEq
  fEx fun d => fEx fun u => fIsF x (otP (pv d) (bvP (pv d)) (pv u) (pv u)),
  -- otPv
  fEx fun d => fEx fun a => fEx fun u => fIsF x (otP (pv d) (pvP (pv a)) (pv u) (pvP (pv a))),
  -- otZ
  fEx fun d => fEx fun u => fIsF x (otP (pv d) zP (pv u) zP),
  -- otS
  fEx fun d => fEx fun w => fEx fun u => fEx fun r => fAnds [fIsF x (otP (pv d) (sP (pv w)) (pv u) (sP (pv r))), fPremF s t i (otP (pv d) (pv w) (pv u) (pv r))],
  -- otA
  fEx fun d => fEx fun w₁ => fEx fun w₂ => fEx fun u => fEx fun r₁ => fEx fun r₂ => fAnds [fIsF x (otP (pv d) (aP (pv w₁) (pv w₂)) (pv u) (aP (pv r₁) (pv r₂))), fPremF s t i (otP (pv d) (pv w₁) (pv u) (pv r₁)), fPremF s t i (otP (pv d) (pv w₂) (pv u) (pv r₂))],
  -- otM
  fEx fun d => fEx fun w₁ => fEx fun w₂ => fEx fun u => fEx fun r₁ => fEx fun r₂ => fAnds [fIsF x (otP (pv d) (mP (pv w₁) (pv w₂)) (pv u) (mP (pv r₁) (pv r₂))), fPremF s t i (otP (pv d) (pv w₁) (pv u) (pv r₁)), fPremF s t i (otP (pv d) (pv w₂) (pv u) (pv r₂))],
  -- ofEq
  fEx fun d => fEx fun w₁ => fEx fun w₂ => fEx fun u => fEx fun r₁ => fEx fun r₂ => fAnds [fIsF x (ofP (pv d) (eqP (pv w₁) (pv w₂)) (pv u) (eqP (pv r₁) (pv r₂))), fPremF s t i (otP (pv d) (pv w₁) (pv u) (pv r₁)), fPremF s t i (otP (pv d) (pv w₂) (pv u) (pv r₂))],
  -- ofBot
  fEx fun d => fEx fun u => fIsF x (ofP (pv d) botP (pv u) botP),
  -- ofAnd
  fEx fun d => fEx fun φ => fEx fun ψ => fEx fun u => fEx fun φ' => fEx fun ψ' => fAnds [fIsF x (ofP (pv d) (andP (pv φ) (pv ψ)) (pv u) (andP (pv φ') (pv ψ'))), fPremF s t i (ofP (pv d) (pv φ) (pv u) (pv φ')), fPremF s t i (ofP (pv d) (pv ψ) (pv u) (pv ψ'))],
  -- ofOr
  fEx fun d => fEx fun φ => fEx fun ψ => fEx fun u => fEx fun φ' => fEx fun ψ' => fAnds [fIsF x (ofP (pv d) (orP (pv φ) (pv ψ)) (pv u) (orP (pv φ') (pv ψ'))), fPremF s t i (ofP (pv d) (pv φ) (pv u) (pv φ')), fPremF s t i (ofP (pv d) (pv ψ) (pv u) (pv ψ'))],
  -- ofImp
  fEx fun d => fEx fun φ => fEx fun ψ => fEx fun u => fEx fun φ' => fEx fun ψ' => fAnds [fIsF x (ofP (pv d) (impP (pv φ) (pv ψ)) (pv u) (impP (pv φ') (pv ψ'))), fPremF s t i (ofP (pv d) (pv φ) (pv u) (pv φ')), fPremF s t i (ofP (pv d) (pv ψ) (pv u) (pv ψ'))],
  -- ofEx
  fEx fun d => fEx fun φ => fEx fun u => fEx fun φ' => fAnds [fIsF x (ofP (pv d) (exP (pv φ)) (pv u) (exP (pv φ'))), fPremF s t i (ofP (ps (pv d)) (pv φ) (pv u) (pv φ'))],
  -- ofAll
  fEx fun d => fEx fun φ => fEx fun u => fEx fun φ' => fAnds [fIsF x (ofP (pv d) (allP (pv φ)) (pv u) (allP (pv φ'))), fPremF s t i (ofP (ps (pv d)) (pv φ) (pv u) (pv φ'))],
  -- ctPv
  fEx fun a => fIsF x (ctP (pvP (pv a))),
  -- ctZ
  fIsF x (ctP zP),
  -- ctS
  fEx fun w => fAnds [fIsF x (ctP (sP (pv w))), fPremF s t i (ctP (pv w))],
  -- ctA
  fEx fun w => fEx fun u => fAnds [fIsF x (ctP (aP (pv w) (pv u))), fPremF s t i (ctP (pv w)), fPremF s t i (ctP (pv u))],
  -- ctM
  fEx fun w => fEx fun u => fAnds [fIsF x (ctP (mP (pv w) (pv u))), fPremF s t i (ctP (pv w)), fPremF s t i (ctP (pv u))],
  -- hyp
  fEx fun φ => fEx fun G => fIsF x (pfP (cnsP (pv φ) (pv G)) (pv φ)),
  -- weak
  fEx fun φ => fEx fun ψ => fEx fun G => fAnds [fIsF x (pfP (cnsP (pv ψ) (pv G)) (pv φ)), fPremF s t i (pfP (pv G) (pv φ))],
  -- andI
  fEx fun G => fEx fun φ => fEx fun ψ => fAnds [fIsF x (pfP (pv G) (andP (pv φ) (pv ψ))), fPremF s t i (pfP (pv G) (pv φ)), fPremF s t i (pfP (pv G) (pv ψ))],
  -- andE₁
  fEx fun G => fEx fun φ => fEx fun ψ => fAnds [fIsF x (pfP (pv G) (pv φ)), fPremF s t i (pfP (pv G) (andP (pv φ) (pv ψ)))],
  -- andE₂
  fEx fun G => fEx fun φ => fEx fun ψ => fAnds [fIsF x (pfP (pv G) (pv ψ)), fPremF s t i (pfP (pv G) (andP (pv φ) (pv ψ)))],
  -- orI₁
  fEx fun G => fEx fun φ => fEx fun ψ => fAnds [fIsF x (pfP (pv G) (orP (pv φ) (pv ψ))), fPremF s t i (pfP (pv G) (pv φ))],
  -- orI₂
  fEx fun G => fEx fun φ => fEx fun ψ => fAnds [fIsF x (pfP (pv G) (orP (pv φ) (pv ψ))), fPremF s t i (pfP (pv G) (pv ψ))],
  -- orE
  fEx fun G => fEx fun φ => fEx fun ψ => fEx fun χ => fAnds [fIsF x (pfP (pv G) (pv χ)), fPremF s t i (pfP (pv G) (orP (pv φ) (pv ψ))), fPremF s t i (pfP (cnsP (pv φ) (pv G)) (pv χ)), fPremF s t i (pfP (cnsP (pv ψ) (pv G)) (pv χ))],
  -- impI
  fEx fun G => fEx fun φ => fEx fun ψ => fAnds [fIsF x (pfP (pv G) (impP (pv φ) (pv ψ))), fPremF s t i (pfP (cnsP (pv φ) (pv G)) (pv ψ))],
  -- impE
  fEx fun G => fEx fun φ => fEx fun ψ => fAnds [fIsF x (pfP (pv G) (pv ψ)), fPremF s t i (pfP (pv G) (impP (pv φ) (pv ψ))), fPremF s t i (pfP (pv G) (pv φ))],
  -- botE
  fEx fun G => fEx fun φ => fAnds [fIsF x (pfP (pv G) (pv φ)), fPremF s t i (pfP (pv G) botP)],
  -- allI
  fEx fun G => fEx fun φ => fEx fun a => fEx fun φ' => fAnds [fIsF x (pfP (pv G) (allP (pv φ))), fPremF s t i (ofP (pn 0) (pv φ) (pvP (pv a)) (pv φ')), fPremF s t i (pfP (pv G) (pv φ')), fLtF G a, fLtF φ a],
  -- ocI
  fEx fun φ => fEx fun w => fEx fun φ' => fAnds [fIsF x (ocP (pv φ) (pv w) (pv φ')), fPremF s t i (ofP (pn 0) (pv φ) (pv w) (pv φ')), fPremF s t i (ctP (pv w))],
  -- ioI
  fEx fun φ => fEx fun a => fEx fun φ₀ => fEx fun φa => fEx fun φs => fAnds [fIsF x (ioP (pv φ) (pv a) (pv φ₀) (pv φa) (pv φs)), fPremF s t i (ofP (pn 0) (pv φ) zP (pv φ₀)), fPremF s t i (ofP (pn 0) (pv φ) (pvP (pv a)) (pv φa)), fPremF s t i (ofP (pn 0) (pv φ) (sP (pvP (pv a))) (pv φs))],
  -- eoI
  fEx fun φ => fEx fun w => fEx fun u => fEx fun φt => fEx fun φu => fAnds [fIsF x (eoP (pv φ) (pv w) (pv u) (pv φt) (pv φu)), fPremF s t i (ocP (pv φ) (pv w) (pv φt)), fPremF s t i (ocP (pv φ) (pv u) (pv φu))],
  -- allE
  fEx fun G => fEx fun φ => fEx fun u => fEx fun φ' => fAnds [fIsF x (pfP (pv G) (pv φ')), fPremF s t i (pfP (pv G) (allP (pv φ))), fPremF s t i (ocP (pv φ) (pv u) (pv φ'))],
  -- exI
  fEx fun G => fEx fun φ => fEx fun u => fEx fun φ' => fAnds [fIsF x (pfP (pv G) (exP (pv φ))), fPremF s t i (pfP (pv G) (pv φ')), fPremF s t i (ocP (pv φ) (pv u) (pv φ'))],
  -- exE
  fEx fun G => fEx fun φ => fEx fun ψ => fEx fun a => fEx fun φ' => fAnds [fIsF x (pfP (pv G) (pv ψ)), fPremF s t i (pfP (pv G) (exP (pv φ))), fPremF s t i (ofP (pn 0) (pv φ) (pvP (pv a)) (pv φ')), fPremF s t i (pfP (cnsP (pv φ') (pv G)) (pv ψ)), fLtF G a, fLtF φ a, fLtF ψ a],
  -- refl
  fEx fun G => fEx fun w => fIsF x (pfP (pv G) (eqP (pv w) (pv w))),
  -- eqSubst
  fEx fun G => fEx fun φ => fEx fun w => fEx fun u => fEx fun φt => fEx fun φu => fAnds [fIsF x (pfP (pv G) (pv φu)), fPremF s t i (pfP (pv G) (eqP (pv w) (pv u))), fPremF s t i (eoP (pv φ) (pv w) (pv u) (pv φt) (pv φu)), fPremF s t i (pfP (pv G) (pv φt))],
  -- zeroNeSucc
  fEx fun G => fEx fun w => fAnds [fIsF x (pfP (pv G) botP), fPremF s t i (pfP (pv G) (eqP zP (sP (pv w))))],
  -- succInj
  fEx fun G => fEx fun w => fEx fun u => fAnds [fIsF x (pfP (pv G) (eqP (pv w) (pv u))), fPremF s t i (pfP (pv G) (eqP (sP (pv w)) (sP (pv u))))],
  -- addZero
  fEx fun G => fEx fun w => fIsF x (pfP (pv G) (eqP (aP (pv w) zP) (pv w))),
  -- addSucc
  fEx fun G => fEx fun w => fEx fun u => fIsF x (pfP (pv G) (eqP (aP (pv w) (sP (pv u))) (sP (aP (pv w) (pv u))))),
  -- mulZero
  fEx fun G => fEx fun w => fIsF x (pfP (pv G) (eqP (mP (pv w) zP) zP)),
  -- mulSucc
  fEx fun G => fEx fun w => fEx fun u => fIsF x (pfP (pv G) (eqP (mP (pv w) (sP (pv u))) (aP (mP (pv w) (pv u)) (pv w)))),
  -- ind
  fEx fun G => fEx fun φ => fEx fun a => fEx fun φ₀ => fEx fun φa => fEx fun φs => fAnds [fIsF x (pfP (pv G) (allP (pv φ))), fPremF s t i (ioP (pv φ) (pv a) (pv φ₀) (pv φa) (pv φs)), fPremF s t i (pfP (pv G) (pv φ₀)), fPremF s t i (pfP (pv G) (impP (pv φa) (pv φs))), fLtF G a, fLtF φ a]]

end RulesF
