## 《农村集体经济组织法》的争议解决、决定撤销与责任

第五十六条给出调解、仲裁、诉讼三者之间的选择结构，第五十七条给决定撤销之诉加了两道除斥期间，第五十八条把责任拆成四段阶梯并另设担保无效，第六十条的派生诉讼带两个硬门槛。模块 `CollectiveEconomicOrganizationRemedies.lean` 覆盖第 8、56 至 61、63 条，共 47 条定理。

### 调解不是仲裁与诉讼的前置

`routeAvailable` 把「不愿调解」与「调解不成」建成两个独立触发事实：任一声明或发生，仲裁与诉讼同时开启（`declined_mediation_opens_both`、`failed_mediation_opens_both`）；两者都未出现时仲裁与诉讼尚未开启（`pending_mediation_keeps_routes_closed`）。更能定性的一条是 `arbitration_not_prerequisite_for_litigation`：仲裁与诉讼在条文里并列（「可以……也可以直接向人民法院提起诉讼」），不存在「先裁后审」的层级。调解本身自始可用（`mediation_always_available`），这与「调解是前置」是两件事。

### 检察公益诉讼受公共利益限定

第五十六条第二款要求两个要件同时具备：确认成员身份时侵害妇女合法权益，**且**导致社会公共利益受损。`procuratorateMayAct` 因此是合取：仅侵害妇女权益而未损及公共利益，不触发检察建议与公益诉讼（`procuratorate_requires_public_interest`）。这条限定防止把公益诉讼读成对成员身份争议的一般监督通道（`procuratorate_requires_harm_to_women`）。

### 两道除斥期间各自独立

第五十七条第二款有两个起算点不同的期间：自知道或者应当知道撤销事由之日起一年，自该决定作出之日起五年，**任一**届满撤销权即消灭。模块以日为单位（`withinOneYear`、`withinFiveYears`），逐点固定四个边界：第 365 日仍在期内、第 366 日已逾期、第 1825 日仍在期内、第 1826 日已逾期。两条独立性定理最能防止实务误算：一年内但已过五年的仍然消灭（`five_year_cap_independent`），五年内但已过一年的同样消灭（`one_year_cap_independent`）。

「一年按 365 日、五年按 1825 日计」是建模换算，已登记为 `assumptions`，不说成法条明文。

### 撤销与善意相对人保护是两件事

第五十七条第一款后半句只保护「按照该决定与善意相对人形成的民事法律关系」，不阻止撤销决定本身。模块把两者建成独立判断并以 `revocation_and_protection_separable` 固定其分离性：撤销权成立（前提是原告为受侵害成员、决定侵害其权益、期间未届满）不因存在善意相对人而受阻；保护只作用于已经形成的法律关系。原告不适格（`non_member_cannot_revoke`）或决定未侵害权益（`no_infringement_no_revocation`）时，撤销请求不成立。

### 责任阶梯的四段都以同一前提开头

第五十八条第一款四段后果——责令限期改正、情节严重的处分或行政处罚、造成损失的赔偿责任、构成犯罪的刑事责任——都以「有第三十五条第二款所列行为」为前提，故 `no_act_no_liability` 一次性排除四种责任。其余三条固定阶梯的层次：责令改正不要求情节严重（`correction_without_seriousness`）、未达严重不进入处分与处罚（`no_disciplinary_without_seriousness`）、未造成损失不产生赔偿责任（`no_compensation_without_loss`）；处分与赔偿可以并用，不是择一（`discipline_and_compensation_coexist`）。

第二款的担保无效是**绝对**无效：以集体财产为本人或者他人债务提供担保的，担保无效，条文没有设善意例外，模块不代设（`collective_property_guarantee_invalid`）。

### 派生诉讼的两个硬门槛

第六十条第二款要求「十名以上具有完全民事行为能力的成员」书面请求：九名不足（`nine_members_insufficient`），十名达到（`ten_members_qualified`）。第三款的开启条件是拒绝起诉**或者**自收到请求之日起十五日内未起诉：第十五日届满（`fifteenth_day_expired`），第十四日尚未届满（`fourteenth_day_not_expired`）；拒绝起诉即刻开启、无须等满十五日（`refusal_opens_immediately`），两者都未出现时成员不得提前起诉（`waiting_period_blocks_premature_suit`）。派生诉讼的利益归组织（`derivative_action_for_organization`），这也是它与成员个人诉讼的分界。

### 其余通道

第五十九条给组织自身诉权（存在侵害即可起诉）；第六十一条对违法章程与决定设责令改正，两种违法任一成立即触发（`correctionOrderAvailable`），合法时不动用（`lawful_no_correction`）；第六十三条给针对行政行为的行政复议与行政诉讼，它与第五十六条的内部争议通道互不重叠（`administrative_and_internal_channels_distinct`）。

### 法源与模型登记

| 模块 | 法源编号 | 版本 | 登记条文 |
|---|---|---|---|
| `CollectiveEconomicOrganizationRemedies.lean` | `collective_economic_organization_law` | 2024-06-28 | 第 8、56、57、58、59、60、61、63 条 |

`statuteText` 以第八条为主法源（第八条第三款的妇女权益平等保护与第五十六条第二款的公益诉讼共用同一组事实），其余七条以 `supporting` 登记；`moduleJudgments` 登记 25 项实质判断。

### 不建模的部分

第三十五条第二款十项禁止行为本身在组织机构模块登记，本模块只使用「有该款行为」这一结论性事实；处分、行政处罚与刑事责任的具体种类与幅度属监察、行政处罚与刑法的射程；第六十二条对政府非法干预的认定属行政审查，不在本模块。当事人是否不愿调解、何时知道撤销事由、相对人是否善意、监事会何时收到请求均属 `externalFacts`。
