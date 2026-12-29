import ShorECDLP.Submission.Entrant.WR2AHybrid
import ShorECDLP.Submission.Entrant.WR2ATwoChunk

set_option Elab.async false

section
namespace ShorECDLP.Entrant.PMFusedWalk.WR2ATwoStage
open ShorECDLP.Entrant.PMFusedWalk
open ShorECDLP.Entrant.Env460Walk
set_option maxHeartbeats 1200000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false

/-! Auto-generated exact R1K..R4K, freePool0K..3K & pmRemC345K tables for WR 2A (100% verified collision-free across t=177..438,
    pmDec0 & pmDec1 disjoint from R1..R4, same-index moveReg invariant, R4 subset clean345K). -/

def pmR1K : List Nat := [1540, 1541, 1542, 1543, 1544, 1545, 1546, 1547, 1548, 1549, 1550, 1551, 1552, 1553, 1554, 1555, 1556, 1557, 1558, 1559, 1560, 1561, 1562, 1563, 1564, 1565, 1566, 1567, 1568, 1569, 1570, 1571, 1572, 1573, 1574, 1575, 1576, 1577, 1578, 1579, 1580, 1581, 1582, 1583, 1584, 1585, 1586, 1587, 1588, 1589, 1590, 1591, 1592, 1593, 1594, 1595, 1596, 1597, 1598, 1599, 1600, 1601, 1602, 1603, 1604, 1605, 1606, 1607, 1608, 1609, 1610, 1611, 1612, 1613, 1614, 932, 933, 934, 935, 1616, 1617, 1619, 1620, 1621, 1622, 1623, 1624, 1625, 1626, 1627, 1628, 1629, 1630, 1631, 1632, 1633, 1634, 1635, 1636, 1637, 1638, 1639, 1640, 1641, 1642, 1643, 1644, 1645, 1646, 1647, 1648, 1649, 1650, 1651, 1652, 1653, 1654, 1655, 1656, 1658, 1660, 1663, 1665, 1668, 1670, 1673, 1675, 1678, 1680, 1683, 1685, 1688, 1690, 1693, 1695, 1698, 1700, 1703, 1705, 1708, 1710, 1713, 1715, 1718, 1720, 1723, 1725, 1728, 1730, 1733, 1735, 1738, 1740, 1743, 1745, 1748, 1750, 1753, 1755, 1758, 1760, 1763, 1765, 1768, 1770, 936, 937, 938, 939, 940, 941, 942, 943, 944, 945, 946, 947, 948, 949, 950, 1657, 1659, 1661, 1662, 1664, 1666, 1667, 1669, 1671, 1672, 1674, 1676, 1677, 1679, 1681, 1682, 1684, 1686, 1687, 1689, 1691, 1692, 1694, 1696, 951, 952, 953, 954, 955, 956, 957, 958, 959, 960, 961, 962, 963, 964, 965, 966, 967, 968, 969, 970, 971, 972, 973, 974, 975, 1697, 1699, 1701, 1702, 1704, 1706, 1707, 1709, 1711, 1712, 1714, 1716, 1717, 1719, 1721, 1722, 1724, 1726, 1727, 1729, 1731, 1732, 1734, 1736, 1737, 1739, 1741]

def pmR2K : List Nat := [1540, 1541, 1542, 1543, 1544, 1545, 1546, 1547, 1548, 1549, 1550, 1551, 1552, 1553, 1554, 1555, 1556, 1557, 1558, 1559, 1560, 1561, 1562, 1563, 1564, 1565, 1566, 1567, 1568, 1569, 1570, 1571, 1572, 1573, 1574, 1575, 1576, 1577, 1578, 1579, 1580, 1581, 1582, 1583, 1584, 1585, 1586, 1587, 1588, 1589, 1590, 1591, 1592, 1593, 1594, 1595, 1596, 1597, 1598, 1599, 1600, 1601, 1602, 1603, 1604, 1605, 1606, 1607, 1608, 1609, 1610, 1611, 1612, 1613, 1614, 932, 933, 934, 935, 1616, 1617, 1619, 1620, 1621, 1622, 1623, 1624, 1625, 1626, 1627, 1628, 1629, 1630, 1631, 1632, 1633, 1634, 1635, 1636, 1637, 1638, 1639, 1640, 1641, 1642, 1643, 1644, 1645, 1646, 1647, 1648, 1649, 1650, 1651, 1652, 1653, 1654, 1655, 1656, 1658, 1660, 1663, 1665, 1668, 1670, 1673, 1675, 1678, 1680, 1683, 1685, 1688, 1690, 1693, 1695, 885, 886, 887, 888, 889, 890, 891, 892, 893, 894, 895, 896, 897, 898, 899, 900, 901, 902, 903, 904, 905, 906, 907, 908, 909, 910, 911, 912, 913, 914, 936, 937, 938, 939, 940, 941, 942, 943, 944, 945, 946, 947, 948, 949, 950, 1657, 1659, 1661, 1662, 1664, 1666, 1667, 1669, 1671, 1672, 1674, 1676, 1677, 1679, 1681, 1682, 1684, 1686, 1687, 1689, 1691, 1692, 1694, 1696, 915, 916, 917, 918, 919, 920, 921, 922, 923, 924, 925, 926, 927, 928, 929, 930, 1206, 1208, 1211, 1213, 1216, 1218, 1221, 1223, 1226, 1228, 1231, 1233, 1236, 1238, 1241, 1243, 1246, 1248, 1251, 1253, 1256, 1258, 1261, 1263, 1266, 1268, 1271, 1273, 1276, 1278, 1281, 1283, 1773, 1775, 1778, 1780]

def pmR3K : List Nat := [1540, 1541, 1542, 1543, 1544, 1545, 1546, 1547, 1548, 1549, 1550, 1551, 1552, 1553, 1554, 1555, 1556, 1557, 1558, 1559, 1560, 1561, 1562, 1563, 1564, 1565, 1566, 1567, 1568, 1569, 1570, 1571, 1572, 1573, 1574, 1575, 1576, 1577, 1578, 1579, 1580, 1581, 1582, 1583, 1584, 1585, 1586, 1587, 1588, 1589, 1590, 1591, 1592, 1593, 1594, 1595, 1596, 1597, 1598, 1599, 1600, 1601, 1602, 1603, 1604, 1605, 1606, 1607, 1608, 1609, 1610, 1611, 1612, 1613, 1614, 932, 933, 934, 935, 1616, 1617, 1619, 1620, 1621, 1622, 1623, 1624, 1625, 1626, 1627, 1628, 1629, 1630, 1631, 1632, 1633, 1634, 1635, 1636, 1637, 1638, 1639, 1640, 1641, 1642, 1643, 1644, 1645, 1646, 1647, 1648, 1649, 1650, 1651, 1652, 1653, 1654, 1655, 1656, 835, 836, 837, 838, 839, 840, 841, 842, 843, 844, 845, 846, 847, 848, 849, 850, 885, 886, 887, 888, 889, 890, 891, 892, 893, 894, 895, 896, 897, 898, 899, 900, 901, 902, 903, 904, 905, 906, 907, 908, 909, 910, 911, 912, 913, 914, 851, 852, 853, 854, 855, 856, 857, 858, 859, 860, 861, 862, 863, 864, 865, 866, 867, 868, 869, 870, 871, 872, 873, 874, 875, 876, 877, 878, 879, 880, 881, 882, 883, 884, 1698, 1700, 1703, 1705, 1708, 915, 916, 917, 918, 919, 920, 921, 922, 923, 924, 925, 926, 927, 928, 929, 930, 1206, 1208, 1211, 1213, 1216, 1218, 1221, 1223, 1226, 1228, 1231, 1233, 1236, 1238, 1241, 1243, 1246, 1248, 1251, 1253, 1256, 1258, 1261, 1263, 1266, 1268, 1271, 1273, 1276, 1278, 1281, 1283, 1773, 1775, 1778, 1780]

def pmR4K : List Nat := [1540, 1541, 1542, 1543, 1544, 1545, 1546, 1547, 1548, 1549, 1550, 1551, 1552, 1553, 1554, 1555, 1556, 1557, 1558, 1559, 1560, 1561, 1562, 1563, 1564, 1565, 1566, 1567, 1568, 1569, 1570, 1571, 1572, 1573, 1574, 1575, 1576, 1577, 1578, 1579, 1580, 1581, 1582, 1583, 1584, 1585, 1586, 1587, 1588, 1589, 1590, 1591, 1592, 1593, 1594, 1595, 1596, 1597, 1598, 1599, 1600, 1601, 1602, 1603, 1604, 1605, 1606, 1607, 1608, 1609, 1610, 1611, 1612, 1613, 1614, 811, 812, 813, 814, 815, 816, 817, 818, 819, 820, 821, 822, 823, 824, 825, 826, 827, 828, 829, 830, 831, 832, 833, 834, 1658, 1660, 1663, 1665, 1668, 1670, 1673, 1675, 1678, 1680, 1683, 1685, 1688, 1690, 1693, 1695, 1710, 1713, 1715, 1718, 835, 836, 837, 838, 839, 840, 841, 842, 843, 844, 845, 846, 847, 848, 849, 850, 885, 886, 887, 888, 889, 890, 891, 892, 893, 894, 895, 896, 897, 898, 899, 900, 901, 902, 903, 904, 905, 906, 907, 908, 909, 910, 911, 912, 913, 914, 851, 852, 853, 854, 855, 856, 857, 858, 859, 860, 861, 862, 863, 864, 865, 866, 867, 868, 869, 870, 871, 872, 873, 874, 875, 876, 877, 878, 879, 880, 881, 882, 883, 884, 1698, 1700, 1703, 1705, 1708, 915, 916, 917, 918, 919, 920, 921, 922, 923, 924, 925, 926, 927, 928, 929, 930, 1206, 1208, 1211, 1213, 1216, 1218, 1221, 1223, 1226, 1228, 1231, 1233, 1236, 1238, 1241, 1243, 1246, 1248, 1251, 1253, 1256, 1258, 1261, 1263, 1266, 1268, 1271, 1273, 1276, 1278, 1281, 1283, 1773, 1775, 1778, 1780]

def pmRemC345K : List Nat := [770, 771, 772, 773, 774, 775, 776, 777, 778, 779, 780, 781, 782, 783, 784, 785, 786, 787, 788, 789, 790, 791, 792, 793, 794, 795, 796, 797, 798, 799, 800, 801, 802, 803, 804, 805, 806, 807, 808, 809, 810, 932, 933, 934, 1795, 1793, 1790, 1788, 1785, 1783, 1770, 1768, 1765, 1763, 1760, 1758, 1755, 1753, 1750, 1748, 1745, 1743, 1740, 1738, 1735, 1733, 1730, 1728, 1725, 1723, 1720, 1655, 1653, 1650, 1648, 1645, 1643, 1640, 1638, 1635, 1633, 1630, 1628, 1625, 1623, 1620, 1618]

def freePool0K : List Nat := [770, 771, 772, 773, 774, 775, 776, 777, 778, 779, 780, 781, 782, 783, 784, 785, 786, 787, 788, 789, 790, 791, 792, 793, 794, 795, 796, 797, 798, 799, 800, 801, 802, 803, 804, 805, 806, 807, 808, 809, 810, 811, 812, 813, 814, 815, 816, 817, 818, 819, 820, 821, 822, 823, 824, 825, 826, 827, 828, 829, 830, 831, 832, 833, 834, 835, 836, 837, 838, 839, 840, 841, 842, 843, 844, 845, 846, 847, 848, 849, 850, 851, 852, 853, 854, 855, 856, 857, 858, 859, 860, 861, 862, 863, 864, 865, 866, 867, 868, 869, 870, 871, 872, 873, 874, 875, 876, 877, 878, 879, 880, 881, 882, 883, 884, 885, 886, 887, 888, 889, 890, 891, 892, 893, 894, 895, 896, 897, 898, 899, 900, 901, 902, 903, 904, 905, 906, 907, 908, 909, 910, 911, 912, 913, 914, 915, 916, 917, 918, 919, 920, 921, 922, 923, 924, 925, 926, 927, 928, 929, 930, 931, 976, 977, 978, 979, 980, 981, 982, 983, 984, 985, 986, 987, 988, 989, 990, 991, 992, 993, 994, 995, 996, 997, 998, 999, 1000, 1001, 1002, 1003, 1004, 1005, 1006, 1007, 1008, 1009, 1010, 1011, 1012, 1013, 1014, 1015, 1016, 1017, 1018, 1019, 1020, 1021, 1022, 1023, 1024, 1025, 1026, 1027, 1204, 1205, 1206, 1207, 1208, 1209, 1210, 1211, 1212, 1213, 1214, 1215, 1216, 1217, 1218, 1219, 1220, 1221, 1222, 1223, 1224, 1225, 1226, 1227, 1228, 1229, 1230, 1231, 1232, 1233, 1234, 1235, 1236, 1237, 1238, 1239, 1240, 1241, 1242, 1243, 1244, 1245, 1246, 1247, 1248, 1249, 1250, 1251, 1252, 1253, 1254, 1255, 1256, 1257, 1258, 1259, 1260, 1261, 1262, 1263, 1264, 1265, 1266, 1267, 1268, 1269, 1270, 1271, 1272, 1273, 1274, 1275, 1276, 1277, 1278, 1279, 1280, 1281, 1282, 1283, 1615, 1618, 1742, 1744, 1746, 1747, 1749, 1751, 1752, 1754, 1756, 1757, 1759, 1761, 1762, 1764, 1766, 1767, 1769, 1771, 1772, 1773, 1774, 1775, 1776, 1777, 1778, 1779, 1780, 1781, 1782, 1783, 1784, 1785, 1786, 1787, 1788, 1789, 1790, 1791, 1792, 1793, 1794, 1795, 1796]

def freePool1K : List Nat := [770, 771, 772, 773, 774, 775, 776, 777, 778, 779, 780, 781, 782, 783, 784, 785, 786, 787, 788, 789, 790, 791, 792, 793, 794, 795, 796, 797, 798, 799, 800, 801, 802, 803, 804, 805, 806, 807, 808, 809, 810, 811, 812, 813, 814, 815, 816, 817, 818, 819, 820, 821, 822, 823, 824, 825, 826, 827, 828, 829, 830, 831, 832, 833, 834, 835, 836, 837, 838, 839, 840, 841, 842, 843, 844, 845, 846, 847, 848, 849, 850, 851, 852, 853, 854, 855, 856, 857, 858, 859, 860, 861, 862, 863, 864, 865, 866, 867, 868, 869, 870, 871, 872, 873, 874, 875, 876, 877, 878, 879, 880, 881, 882, 883, 884, 931, 951, 952, 953, 954, 955, 956, 957, 958, 959, 960, 961, 962, 963, 964, 965, 966, 967, 968, 969, 970, 971, 972, 973, 974, 975, 976, 977, 978, 979, 980, 981, 982, 983, 984, 985, 986, 987, 988, 989, 990, 991, 992, 993, 994, 995, 996, 997, 998, 999, 1000, 1001, 1002, 1003, 1004, 1005, 1006, 1007, 1008, 1009, 1010, 1011, 1012, 1013, 1014, 1015, 1016, 1017, 1018, 1019, 1020, 1021, 1022, 1023, 1024, 1025, 1026, 1027, 1204, 1205, 1207, 1209, 1210, 1212, 1214, 1215, 1217, 1219, 1220, 1222, 1224, 1225, 1227, 1229, 1230, 1232, 1234, 1235, 1237, 1239, 1240, 1242, 1244, 1245, 1247, 1249, 1250, 1252, 1254, 1255, 1257, 1259, 1260, 1262, 1264, 1265, 1267, 1269, 1270, 1272, 1274, 1275, 1277, 1279, 1280, 1282, 1615, 1618, 1697, 1698, 1699, 1700, 1701, 1702, 1703, 1704, 1705, 1706, 1707, 1708, 1709, 1710, 1711, 1712, 1713, 1714, 1715, 1716, 1717, 1718, 1719, 1720, 1721, 1722, 1723, 1724, 1725, 1726, 1727, 1728, 1729, 1730, 1731, 1732, 1733, 1734, 1735, 1736, 1737, 1738, 1739, 1740, 1741, 1742, 1743, 1744, 1745, 1746, 1747, 1748, 1749, 1750, 1751, 1752, 1753, 1754, 1755, 1756, 1757, 1758, 1759, 1760, 1761, 1762, 1763, 1764, 1765, 1766, 1767, 1768, 1769, 1770, 1771, 1772, 1774, 1776, 1777, 1779, 1781, 1782, 1783, 1784, 1785, 1786, 1787, 1788, 1789, 1790, 1791, 1792, 1793, 1794, 1795, 1796]

def freePool2K : List Nat := [770, 771, 772, 773, 774, 775, 776, 777, 778, 779, 780, 781, 782, 783, 784, 785, 786, 787, 788, 789, 790, 791, 792, 793, 794, 795, 796, 797, 798, 799, 800, 801, 802, 803, 804, 805, 806, 807, 808, 809, 810, 811, 812, 813, 814, 815, 816, 817, 818, 819, 820, 821, 822, 823, 824, 825, 826, 827, 828, 829, 830, 831, 832, 833, 834, 931, 936, 937, 938, 939, 940, 941, 942, 943, 944, 945, 946, 947, 948, 949, 950, 951, 952, 953, 954, 955, 956, 957, 958, 959, 960, 961, 962, 963, 964, 965, 966, 967, 968, 969, 970, 971, 972, 973, 974, 975, 976, 977, 978, 979, 980, 981, 982, 983, 984, 985, 986, 987, 988, 989, 990, 991, 992, 993, 994, 995, 996, 997, 998, 999, 1000, 1001, 1002, 1003, 1004, 1005, 1006, 1007, 1008, 1009, 1010, 1011, 1012, 1013, 1014, 1015, 1016, 1017, 1018, 1019, 1020, 1021, 1022, 1023, 1024, 1025, 1026, 1027, 1204, 1205, 1207, 1209, 1210, 1212, 1214, 1215, 1217, 1219, 1220, 1222, 1224, 1225, 1227, 1229, 1230, 1232, 1234, 1235, 1237, 1239, 1240, 1242, 1244, 1245, 1247, 1249, 1250, 1252, 1254, 1255, 1257, 1259, 1260, 1262, 1264, 1265, 1267, 1269, 1270, 1272, 1274, 1275, 1277, 1279, 1280, 1282, 1615, 1618, 1657, 1658, 1659, 1660, 1661, 1662, 1663, 1664, 1665, 1666, 1667, 1668, 1669, 1670, 1671, 1672, 1673, 1674, 1675, 1676, 1677, 1678, 1679, 1680, 1681, 1682, 1683, 1684, 1685, 1686, 1687, 1688, 1689, 1690, 1691, 1692, 1693, 1694, 1695, 1696, 1697, 1699, 1701, 1702, 1704, 1706, 1707, 1709, 1710, 1711, 1712, 1713, 1714, 1715, 1716, 1717, 1718, 1719, 1720, 1721, 1722, 1723, 1724, 1725, 1726, 1727, 1728, 1729, 1730, 1731, 1732, 1733, 1734, 1735, 1736, 1737, 1738, 1739, 1740, 1741, 1742, 1743, 1744, 1745, 1746, 1747, 1748, 1749, 1750, 1751, 1752, 1753, 1754, 1755, 1756, 1757, 1758, 1759, 1760, 1761, 1762, 1763, 1764, 1765, 1766, 1767, 1768, 1769, 1770, 1771, 1772, 1774, 1776, 1777, 1779, 1781, 1782, 1783, 1784, 1785, 1786, 1787, 1788, 1789, 1790, 1791, 1792, 1793, 1794, 1795, 1796]

def freePool3K : List Nat := [770, 771, 772, 773, 774, 775, 776, 777, 778, 779, 780, 781, 782, 783, 784, 785, 786, 787, 788, 789, 790, 791, 792, 793, 794, 795, 796, 797, 798, 799, 800, 801, 802, 803, 804, 805, 806, 807, 808, 809, 810, 931, 932, 933, 934, 935, 936, 937, 938, 939, 940, 941, 942, 943, 944, 945, 946, 947, 948, 949, 950, 951, 952, 953, 954, 955, 956, 957, 958, 959, 960, 961, 962, 963, 964, 965, 966, 967, 968, 969, 970, 971, 972, 973, 974, 975, 976, 977, 978, 979, 980, 981, 982, 983, 984, 985, 986, 987, 988, 989, 990, 991, 992, 993, 994, 995, 996, 997, 998, 999, 1000, 1001, 1002, 1003, 1004, 1005, 1006, 1007, 1008, 1009, 1010, 1011, 1012, 1013, 1014, 1015, 1016, 1017, 1018, 1019, 1020, 1021, 1022, 1023, 1024, 1025, 1026, 1027, 1204, 1205, 1207, 1209, 1210, 1212, 1214, 1215, 1217, 1219, 1220, 1222, 1224, 1225, 1227, 1229, 1230, 1232, 1234, 1235, 1237, 1239, 1240, 1242, 1244, 1245, 1247, 1249, 1250, 1252, 1254, 1255, 1257, 1259, 1260, 1262, 1264, 1265, 1267, 1269, 1270, 1272, 1274, 1275, 1277, 1279, 1280, 1282, 1615, 1616, 1617, 1618, 1619, 1620, 1621, 1622, 1623, 1624, 1625, 1626, 1627, 1628, 1629, 1630, 1631, 1632, 1633, 1634, 1635, 1636, 1637, 1638, 1639, 1640, 1641, 1642, 1643, 1644, 1645, 1646, 1647, 1648, 1649, 1650, 1651, 1652, 1653, 1654, 1655, 1656, 1657, 1659, 1661, 1662, 1664, 1666, 1667, 1669, 1671, 1672, 1674, 1676, 1677, 1679, 1681, 1682, 1684, 1686, 1687, 1689, 1691, 1692, 1694, 1696, 1697, 1699, 1701, 1702, 1704, 1706, 1707, 1709, 1711, 1712, 1714, 1716, 1717, 1719, 1720, 1721, 1722, 1723, 1724, 1725, 1726, 1727, 1728, 1729, 1730, 1731, 1732, 1733, 1734, 1735, 1736, 1737, 1738, 1739, 1740, 1741, 1742, 1743, 1744, 1745, 1746, 1747, 1748, 1749, 1750, 1751, 1752, 1753, 1754, 1755, 1756, 1757, 1758, 1759, 1760, 1761, 1762, 1763, 1764, 1765, 1766, 1767, 1768, 1769, 1770, 1771, 1772, 1774, 1776, 1777, 1779, 1781, 1782, 1783, 1784, 1785, 1786, 1787, 1788, 1789, 1790, 1791, 1792, 1793, 1794, 1795, 1796]

def pmRK (phase : Nat) : List Nat :=
  match phase with | 0 => pmR1K | 1 => pmR2K | 2 => pmR3K | _ => pmR4K

def freePoolK (phase : Nat) : List Nat :=
  match phase with | 0 => freePool0K | 1 => freePool1K | 2 => freePool2K | _ => freePool3K

def pmPhase (i : Nat) : Nat :=
  if i ≤ 281 then 0 else if i ≤ 356 then 1 else if i ≤ 396 then 2 else 3

def isInR0 (k : Nat) : Bool :=
  (if k < 1753 then (if k < 1743 then (if k < 1616 then (if k < 1540 then (932 ≤ k && k ≤ 975) else (1540 ≤ k && k ≤ 1614)) else (if k < 1619 then (1616 ≤ k && k ≤ 1617) else (1619 ≤ k && k ≤ 1741))) else (if k < 1748 then (if k < 1745 then k == 1743 else k == 1745) else (if k < 1750 then k == 1748 else k == 1750))) else (if k < 1763 then (if k < 1758 then (if k < 1755 then k == 1753 else k == 1755) else (if k < 1760 then k == 1758 else k == 1760)) else (if k < 1768 then (if k < 1765 then k == 1763 else k == 1765) else (if k < 1770 then k == 1768 else k == 1770))))

def isInR1 (k : Nat) : Bool :=
  (if k < 1251 then (if k < 1226 then (if k < 1213 then (if k < 1206 then (if k < 932 then (885 ≤ k && k ≤ 930) else (932 ≤ k && k ≤ 950)) else (if k < 1208 then k == 1206 else (if k < 1211 then k == 1208 else k == 1211))) else (if k < 1218 then (if k < 1216 then k == 1213 else k == 1216) else (if k < 1221 then k == 1218 else (if k < 1223 then k == 1221 else k == 1223)))) else (if k < 1238 then (if k < 1231 then (if k < 1228 then k == 1226 else k == 1228) else (if k < 1233 then k == 1231 else (if k < 1236 then k == 1233 else k == 1236))) else (if k < 1243 then (if k < 1241 then k == 1238 else k == 1241) else (if k < 1246 then k == 1243 else (if k < 1248 then k == 1246 else k == 1248))))) else (if k < 1276 then (if k < 1263 then (if k < 1256 then (if k < 1253 then k == 1251 else k == 1253) else (if k < 1258 then k == 1256 else (if k < 1261 then k == 1258 else k == 1261))) else (if k < 1268 then (if k < 1266 then k == 1263 else k == 1266) else (if k < 1271 then k == 1268 else (if k < 1273 then k == 1271 else k == 1273)))) else (if k < 1616 then (if k < 1281 then (if k < 1278 then k == 1276 else k == 1278) else (if k < 1283 then k == 1281 else (if k < 1540 then k == 1283 else (1540 ≤ k && k ≤ 1614)))) else (if k < 1775 then (if k < 1619 then (1616 ≤ k && k ≤ 1617) else (if k < 1773 then (1619 ≤ k && k ≤ 1696) else k == 1773)) else (if k < 1778 then k == 1775 else (if k < 1780 then k == 1778 else k == 1780))))))

def isInR2 (k : Nat) : Bool :=
  (if k < 1258 then (if k < 1228 then (if k < 1213 then (if k < 1206 then (if k < 932 then (835 ≤ k && k ≤ 930) else (932 ≤ k && k ≤ 935)) else (if k < 1208 then k == 1206 else (if k < 1211 then k == 1208 else k == 1211))) else (if k < 1221 then (if k < 1216 then k == 1213 else (if k < 1218 then k == 1216 else k == 1218)) else (if k < 1223 then k == 1221 else (if k < 1226 then k == 1223 else k == 1226)))) else (if k < 1243 then (if k < 1236 then (if k < 1231 then k == 1228 else (if k < 1233 then k == 1231 else k == 1233)) else (if k < 1238 then k == 1236 else (if k < 1241 then k == 1238 else k == 1241))) else (if k < 1251 then (if k < 1246 then k == 1243 else (if k < 1248 then k == 1246 else k == 1248)) else (if k < 1253 then k == 1251 else (if k < 1256 then k == 1253 else k == 1256))))) else (if k < 1540 then (if k < 1271 then (if k < 1263 then (if k < 1261 then k == 1258 else k == 1261) else (if k < 1266 then k == 1263 else (if k < 1268 then k == 1266 else k == 1268))) else (if k < 1278 then (if k < 1273 then k == 1271 else (if k < 1276 then k == 1273 else k == 1276)) else (if k < 1281 then k == 1278 else (if k < 1283 then k == 1281 else k == 1283)))) else (if k < 1705 then (if k < 1698 then (if k < 1616 then (1540 ≤ k && k ≤ 1614) else (if k < 1619 then (1616 ≤ k && k ≤ 1617) else (1619 ≤ k && k ≤ 1656))) else (if k < 1700 then k == 1698 else (if k < 1703 then k == 1700 else k == 1703))) else (if k < 1775 then (if k < 1708 then k == 1705 else (if k < 1773 then k == 1708 else k == 1773)) else (if k < 1778 then k == 1775 else (if k < 1780 then k == 1778 else k == 1780))))))

def isInR3 (k : Nat) : Bool :=
  (if k < 1281 then (if k < 1241 then (if k < 1221 then (if k < 1211 then (if k < 1206 then (811 ≤ k && k ≤ 930) else (if k < 1208 then k == 1206 else k == 1208)) else (if k < 1216 then (if k < 1213 then k == 1211 else k == 1213) else (if k < 1218 then k == 1216 else k == 1218))) else (if k < 1231 then (if k < 1226 then (if k < 1223 then k == 1221 else k == 1223) else (if k < 1228 then k == 1226 else k == 1228)) else (if k < 1236 then (if k < 1233 then k == 1231 else k == 1233) else (if k < 1238 then k == 1236 else k == 1238)))) else (if k < 1261 then (if k < 1251 then (if k < 1246 then (if k < 1243 then k == 1241 else k == 1243) else (if k < 1248 then k == 1246 else k == 1248)) else (if k < 1256 then (if k < 1253 then k == 1251 else k == 1253) else (if k < 1258 then k == 1256 else k == 1258))) else (if k < 1271 then (if k < 1266 then (if k < 1263 then k == 1261 else k == 1263) else (if k < 1268 then k == 1266 else k == 1268)) else (if k < 1276 then (if k < 1273 then k == 1271 else k == 1273) else (if k < 1278 then k == 1276 else k == 1278))))) else (if k < 1690 then (if k < 1670 then (if k < 1660 then (if k < 1540 then (if k < 1283 then k == 1281 else k == 1283) else (if k < 1658 then (1540 ≤ k && k ≤ 1614) else k == 1658)) else (if k < 1665 then (if k < 1663 then k == 1660 else k == 1663) else (if k < 1668 then k == 1665 else k == 1668))) else (if k < 1680 then (if k < 1675 then (if k < 1673 then k == 1670 else k == 1673) else (if k < 1678 then k == 1675 else k == 1678)) else (if k < 1685 then (if k < 1683 then k == 1680 else k == 1683) else (if k < 1688 then k == 1685 else k == 1688)))) else (if k < 1710 then (if k < 1700 then (if k < 1695 then (if k < 1693 then k == 1690 else k == 1693) else (if k < 1698 then k == 1695 else k == 1698)) else (if k < 1705 then (if k < 1703 then k == 1700 else k == 1703) else (if k < 1708 then k == 1705 else k == 1708))) else (if k < 1773 then (if k < 1715 then (if k < 1713 then k == 1710 else k == 1713) else (if k < 1718 then k == 1715 else k == 1718)) else (if k < 1778 then (if k < 1775 then k == 1773 else k == 1775) else (if k < 1780 then k == 1778 else k == 1780))))))

def isInR (phase k : Nat) : Bool :=
  match phase with | 0 => isInR0 k | 1 => isInR1 k | 2 => isInR2 k | _ => isInR3 k

def inSubPoolAllK (k : Nat) : Bool :=
  (770 ≤ k && k ≤ 1027) || (1204 ≤ k && k ≤ 1283) || (1540 ≤ k && k ≤ 1796)

def isLiveLogW (t w l : Nat) : Bool :=
  (1 ≤ l && l < t + w) ||
  (770 ≤ l && l < 770 + w) ||
  (1029 ≤ l && l < 1028 + t &&
    !(let g := (l - 1029) / 5
      let r := (l - 1029) % 5
      5 * g + 6 < t && (r == 2 || r == 4)))

def isLiveLog (t l : Nat) : Bool := isLiveLogW t (env460StageWK t) l

def isTickUsedLogW (i w l : Nat) : Bool :=
  isLiveLogW i w l || l == i + w || l == 1028 + i

def isTickUsedLog (i l : Nat) : Bool := isTickUsedLogW i (env460StageWK i) l

/-- Pure-Bool O(1) exact free predicate on `inSubPoolAllK` wires for tick `i` (`177 ≤ i < 439`). -/
def isTickFreeFast (i w k : Nat) : Bool :=
  if k < 931 then 770 + w ≤ k
  else if k < 1028 then if k == 931 then i < 256 else i + w < 1373 - k
  else if k < 1284 then
    1028 + i < k ||
    (let d := k - 1029; let r := d % 5; (r == 2 || r == 4) && 5 * (d / 5) + 6 < i)
  else
    k + i < 2053 ||
    (let d := 2052 - k; let r := d % 5; (r == 2 || r == 4) && 5 * (d / 5) + 6 < i)

/-- Pure-Bool O(1) exact free predicate on `inSubPoolAllK` wires for stage `t` (`177 ≤ t ≤ 439`). -/
def isStageFreeFast (t w k : Nat) : Bool :=
  if k < 931 then 770 + w ≤ k
  else if k < 1028 then if k == 931 then t ≤ 256 else t + w ≤ 1373 - k
  else if k < 1284 then
    1028 + t ≤ k ||
    (let d := k - 1029; let r := d % 5; (r == 2 || r == 4) && 5 * (d / 5) + 6 < t)
  else
    k + t ≤ 2053 ||
    (let d := 2052 - k; let r := d % 5; (r == 2 || r == 4) && 5 * (d / 5) + 6 < t)

/-- Early-stopping filter taking at most `n` elements matching `p`. -/
def takeFilter (p : Nat → Bool) : Nat → List Nat → List Nat
  | 0, _ => []
  | _, [] => []
  | n + 1, x :: xs => if p x then x :: takeFilter p n xs else takeFilter p (n + 1) xs

theorem takeFilter_sublist (p : Nat → Bool) : ∀ (n : Nat) (l : List Nat), (takeFilter p n l).Sublist l
  | 0, [] => List.Sublist.slnil
  | 0, _ :: _ => List.nil_sublist _
  | _ + 1, [] => List.Sublist.slnil
  | n + 1, x :: xs => by
    unfold takeFilter
    split_ifs
    · exact List.Sublist.cons₂ x (takeFilter_sublist p n xs)
    · exact List.Sublist.cons x (takeFilter_sublist p (n + 1) xs)

theorem takeFilter_mem (p : Nat → Bool) : ∀ (n : Nat) (l : List Nat) (k : Nat),
    k ∈ takeFilter p n l → k ∈ l ∧ p k = true
  | 0, [], _, hk => nomatch hk
  | 0, _ :: _, _, hk => nomatch hk
  | _ + 1, [], _, hk => nomatch hk
  | n + 1, x :: xs, k, hk => by
    unfold takeFilter at hk
    split_ifs at hk with hpx
    · rcases List.mem_cons.mp hk with rfl | hrest
      · exact ⟨List.mem_cons_self, hpx⟩
      · have h := takeFilter_mem p n xs k hrest
        exact ⟨List.mem_cons_of_mem x h.1, h.2⟩
    · have h := takeFilter_mem p (n + 1) xs k hk
      exact ⟨List.mem_cons_of_mem x h.1, h.2⟩

theorem takeFilter_length_le (p : Nat → Bool) : ∀ (n : Nat) (l : List Nat), (takeFilter p n l).length ≤ n
  | 0, [] => Nat.le_refl 0
  | 0, _ :: _ => Nat.le_refl 0
  | n + 1, [] => Nat.zero_le _
  | n + 1, x :: xs => by
    unfold takeFilter
    split_ifs
    · exact Nat.succ_le_succ (takeFilter_length_le p n xs)
    · exact takeFilter_length_le p (n + 1) xs

def carryPhysK (i : Nat) : List Nat :=
  takeFilter (isTickFreeFast i (env460StageWK i)) (Env460Walk.env460PostW i - 1) (freePoolK (pmPhase i))

def cuccaroD (i : Nat) : Nat := (Env460Walk.env460PostW i - 1) - (carryPhysK i).length

def workFusedK (g : Nat) : List Nat :=
  let t := 5 * g + 6
  let ph := pmPhase (5 * g + 5)
  let need := if g ≤ 46 then 129 else 86
  takeFilter (isStageFreeFast t (env460StageWK t)) need (freePoolK ph)

def work177K : List Nat :=
  let c342 := clean345K.getD 342 0
  let c3_5 := phi449K (codec3IdK 5)
  let w177 := env460StageWK 177
  takeFilter (fun k => isStageFreeFast 177 w177 k && k != c342 && k != c3_5) 129 freePool0K

-- ── Fast O(N log U) Nodup via 11-bit binary trie + O(N) strict-sorted Nodup ──

inductive NatSet where
  | empty : NatSet
  | leaf : NatSet
  | node : NatSet → NatSet → NatSet

def NatSet.mem : Nat → Nat → NatSet → Bool
  | _, _, .empty => false
  | _, _, .leaf => true
  | 0, _, .node _ _ => false
  | d + 1, k, .node l r => if k % 2 == 0 then l.mem d (k / 2) else r.mem d (k / 2)

def NatSet.insert : Nat → Nat → NatSet → NatSet
  | 0, _, _ => .leaf
  | d + 1, k, .empty =>
    if k % 2 == 0 then .node (NatSet.insert d (k / 2) .empty) .empty
    else .node .empty (NatSet.insert d (k / 2) .empty)
  | d + 1, _, .leaf => .leaf
  | d + 1, k, .node l r =>
    if k % 2 == 0 then .node (l.insert d (k / 2)) r
    else .node l (r.insert d (k / 2))

private theorem NatSet.mem_empty (d k : Nat) : NatSet.empty.mem d k = false := by
  cases d <;> rfl

private theorem NatSet.mem_insert : ∀ (d : Nat) (s : NatSet) (k k' : Nat), k < 2 ^ d → k' < 2 ^ d →
    (s.insert d k).mem d k' = (k' == k || s.mem d k')
  | 0, s, k, k', hk, hk' => by
    have hk0 : k = 0 := by omega
    have hk'0 : k' = 0 := by omega
    subst hk0; subst hk'0; simp [NatSet.insert, NatSet.mem]
  | d + 1, .empty, k, k', hk, hk' => by
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
    have hkd : k / 2 < 2 ^ d := by omega
    have hk'd : k' / 2 < 2 ^ d := by omega
    simp only [NatSet.insert, NatSet.mem_empty, Bool.or_false]
    by_cases h1 : k % 2 = 0 <;> by_cases h2 : k' % 2 = 0
    · simp only [h1, h2, beq_self_eq_true, ↓reduceIte, NatSet.mem]
      rw [NatSet.mem_insert d .empty (k / 2) (k' / 2) hkd hk'd, NatSet.mem_empty, Bool.or_false]
      by_cases heq : k' = k
      · subst heq; simp
      · have hne : k' / 2 ≠ k / 2 := by omega
        rw [beq_false_of_ne heq, beq_false_of_ne hne]
    · have h2f : (k' % 2 == 0) = false := beq_false_of_ne h2
      have hne : k' ≠ k := by omega
      simp [h1, h2f, hne, NatSet.mem, NatSet.mem_empty]
    · have h1f : (k % 2 == 0) = false := beq_false_of_ne h1
      have hne : k' ≠ k := by omega
      simp [h1f, h2, hne, NatSet.mem, NatSet.mem_empty]
    · have h1f : (k % 2 == 0) = false := beq_false_of_ne h1
      have h2f : (k' % 2 == 0) = false := beq_false_of_ne h2
      simp only [h1f, h2f, Bool.false_eq_true, ↓reduceIte, NatSet.mem]
      rw [NatSet.mem_insert d .empty (k / 2) (k' / 2) hkd hk'd, NatSet.mem_empty, Bool.or_false]
      by_cases heq : k' = k
      · subst heq; simp
      · have hne : k' / 2 ≠ k / 2 := by omega
        rw [beq_false_of_ne heq, beq_false_of_ne hne]
  | d + 1, .leaf, _, _, _, _ => by simp [NatSet.insert, NatSet.mem]
  | d + 1, .node l r, k, k', hk, hk' => by
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
    have hkd : k / 2 < 2 ^ d := by omega
    have hk'd : k' / 2 < 2 ^ d := by omega
    simp only [NatSet.insert]
    by_cases h1 : k % 2 = 0 <;> by_cases h2 : k' % 2 = 0
    · simp only [h1, h2, beq_self_eq_true, ↓reduceIte, NatSet.mem]
      rw [NatSet.mem_insert d l (k / 2) (k' / 2) hkd hk'd]
      by_cases heq : k' = k
      · subst heq; simp
      · have hne : k' / 2 ≠ k / 2 := by omega
        rw [beq_false_of_ne heq, beq_false_of_ne hne]
    · have h2f : (k' % 2 == 0) = false := beq_false_of_ne h2
      have hne : k' ≠ k := by omega
      simp [h1, h2f, hne, NatSet.mem]
    · have h1f : (k % 2 == 0) = false := beq_false_of_ne h1
      have hne : k' ≠ k := by omega
      simp [h1f, h2, hne, NatSet.mem]
    · have h1f : (k % 2 == 0) = false := beq_false_of_ne h1
      have h2f : (k' % 2 == 0) = false := beq_false_of_ne h2
      simp only [h1f, h2f, Bool.false_eq_true, ↓reduceIte, NatSet.mem]
      rw [NatSet.mem_insert d r (k / 2) (k' / 2) hkd hk'd]
      by_cases heq : k' = k
      · subst heq; simp
      · have hne : k' / 2 ≠ k / 2 := by omega
        rw [beq_false_of_ne heq, beq_false_of_ne hne]

def nodup11Rec (s : NatSet) : List Nat → Bool
  | [] => true
  | x :: xs => decide (x < 2048) && !s.mem 11 x && nodup11Rec (s.insert 11 x) xs

def nodup11 (l : List Nat) : Bool := nodup11Rec .empty l

private theorem nodup11Rec_sound : ∀ (l : List Nat) (s : NatSet), nodup11Rec s l = true →
    (∀ y ∈ l, y < 2048 ∧ s.mem 11 y = false) ∧ l.Nodup
  | [], _, _ => ⟨(fun _ h => nomatch h), List.nodup_nil⟩
  | x :: xs, s, h => by
    simp only [nodup11Rec, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    have ih := nodup11Rec_sound xs (s.insert 11 x) h.2
    refine ⟨fun y hy => ?_, List.nodup_cons.mpr ⟨fun hmx => ?_, ih.2⟩⟩
    · rcases List.mem_cons.mp hy with rfl | hys
      · exact h.1
      · have hy2 := ih.1 y hys
        have hins := NatSet.mem_insert 11 s x y h.1.1 hy2.1
        rw [hy2.2] at hins
        have hfalse := (Bool.or_eq_false_iff.mp hins.symm).2
        exact ⟨hy2.1, hfalse⟩
    · have hx2 := ih.1 x hmx
      have hins := NatSet.mem_insert 11 s x x h.1.1 h.1.1
      simp only [beq_self_eq_true, Bool.true_or] at hins
      rw [hins] at hx2; cases hx2.2

theorem nodup11_true (l : List Nat) (h : nodup11 l = true) : l.Nodup :=
  (nodup11Rec_sound l .empty h).2

def isStrictSorted : List Nat → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => decide (x < y) && isStrictSorted (y :: rest)

private theorem isStrictSorted_gt : ∀ (l : List Nat) (a : Nat),
    isStrictSorted (a :: l) = true → ∀ y ∈ l, a < y
  | [], _, _, _, hy => nomatch hy
  | x :: xs, a, h, y, hy => by
    simp only [isStrictSorted, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hy with rfl | hxs
    · exact h.1
    · exact Nat.lt_trans h.1 (isStrictSorted_gt xs x h.2 y hxs)

theorem isStrictSorted_nodup : ∀ (l : List Nat), isStrictSorted l = true → l.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_singleton _
  | x :: y :: rest, h => by
    have hgt := isStrictSorted_gt (y :: rest) x h
    simp only [isStrictSorted, Bool.and_eq_true, decide_eq_true_eq] at h
    exact List.nodup_cons.mpr ⟨fun hm => Nat.lt_irrefl x (hgt x hm), isStrictSorted_nodup (y :: rest) h.2⟩

-- ── Pure arithmetic soundness of `isTickFreeFast`, `isStageFreeFast`, `inClean345K` ──

theorem inSubPoolAllK_imp_inPool1065K (k : Nat) (h : inSubPoolAllK k = true) : inPool1065K k = true := by
  simp only [inSubPoolAllK, inPool1065K, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  omega

private theorem hSwapK_35_id (k : Nat) (h1 : k < 276 ∨ 346 ≤ k) (h2 : k < 1029 ∨ 1204 ≤ k) :
    hSwapK 35 k = k := by
  unfold hSwapK
  rw [if_neg (by omega), if_neg (by omega)]

private theorem bSwapK_id (k : Nat) (h1 : k < 346 ∨ 441 < k) (h2 : k < 932 ∨ 1027 < k) :
    bSwapK k = k := by
  unfold bSwapK; rw [if_neg (by omega)]

private theorem aSwapK_id (k : Nat) (h0 : k ≠ 0) (h1 : k ≠ 274) (h2 : k ≠ 275) (h3 : k ≠ 1028) :
    aSwapK k = k := by
  unfold aSwapK
  rw [if_neg h1, if_neg h0, if_neg h2, if_neg h3]

private theorem cSwapK_id (k : Nat) (h1 : k ≠ 1284) (h2 : k ≠ 931) :
    cSwapK k = k := by
  unfold cSwapK; rw [if_neg h1, if_neg h2]

private theorem sig2FK_id_range (k : Nat)
    (h : (1 ≤ k ∧ k ≤ 273) ∨ (770 ≤ k ∧ k ≤ 930) ∨ (1204 ≤ k ∧ k ≤ 1283) ∨ (1540 ≤ k ∧ k ≤ 1796)) :
    sig2FK k = k := by
  unfold sig2FK
  rw [hSwapK_35_id k (by omega) (by omega), bSwapK_id k (by omega) (by omega),
      aSwapK_id k (by omega) (by omega) (by omega) (by omega), cSwapK_id k (by omega) (by omega)]

private theorem sig2FK_bswap_range (k : Nat) (h : (346 ≤ k ∧ k ≤ 441) ∨ (932 ≤ k ∧ k ≤ 1027)) :
    sig2FK k = 1373 - k := by
  unfold sig2FK
  rw [hSwapK_35_id k (by omega) (by omega)]
  have hb : bSwapK k = 1373 - k := by unfold bSwapK; rw [if_pos h]
  rw [hb, aSwapK_id (1373 - k) (by omega) (by omega) (by omega) (by omega),
      cSwapK_id (1373 - k) (by omega) (by omega)]

theorem isTickFreeFast_sound (i w k : Nat) (hi : 177 ≤ i ∧ i < 439) (hw : w ≤ 161)
    (hk : inSubPoolAllK k = true) (hf : isTickFreeFast i w k = true) :
    isTickUsedLogW i w (ob5SigK i (sig2FK k)) = false := by
  simp only [inSubPoolAllK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hk
  have hlt1 : i + w < 770 := by omega
  by_cases h1 : k < 931
  · have hsig : sig2FK k = k := sig2FK_id_range k (Or.inr (Or.inl (by omega)))
    have hob : ob5SigK i k = k := by unfold ob5SigK; rw [if_neg (by omega)]
    rw [hsig, hob]
    simp only [isTickFreeFast, h1, ↓reduceIte, decide_eq_true_eq] at hf
    simp only [isTickUsedLogW, isLiveLogW, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne]
    exact ⟨⟨⟨⟨Or.inr (by omega), Or.inr (by omega)⟩, Or.inl (Or.inl (by omega))⟩, by omega⟩, by omega⟩
  · by_cases h2 : k < 1028
    · by_cases h931 : k = 931
      · subst h931
        have hsig : sig2FK 931 = 1284 := by decide
        have hob : ob5SigK i 1284 = 1284 := by unfold ob5SigK; rw [if_neg (by omega)]
        rw [hsig, hob]
        simp only [isTickFreeFast, show ¬(931 < 931) by omega, show 931 < 1028 by omega,
          beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hf
        simp only [isTickUsedLogW, isLiveLogW, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
          decide_eq_false_iff_not, beq_eq_false_iff_ne]
        exact ⟨⟨⟨⟨Or.inr (by omega), Or.inr (by omega)⟩, Or.inl (Or.inr (by omega))⟩, by omega⟩, by omega⟩
      · have hsig : sig2FK k = 1373 - k := sig2FK_bswap_range k (Or.inr (by omega))
        have hob : ob5SigK i (1373 - k) = 1373 - k := by unfold ob5SigK; rw [if_neg (by omega)]
        rw [hsig, hob]
        have h931f : (k == 931) = false := beq_false_of_ne h931
        simp only [isTickFreeFast, h1, h2, h931f, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hf
        simp only [isTickUsedLogW, isLiveLogW, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
          decide_eq_false_iff_not, beq_eq_false_iff_ne]
        exact ⟨⟨⟨⟨Or.inr (by omega), Or.inl (by omega)⟩, Or.inl (Or.inl (by omega))⟩, by omega⟩, by omega⟩
    · by_cases h3 : k < 1284
      · have hsig : sig2FK k = k := sig2FK_id_range k (Or.inr (Or.inr (Or.inl (by omega))))
        have hob : ob5SigK i k = k := by unfold ob5SigK; rw [if_neg (by omega)]
        rw [hsig, hob]
        simp only [isTickFreeFast, h1, h2, h3, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq, beq_iff_eq] at hf
        simp only [isTickUsedLogW, isLiveLogW, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
          Bool.not_eq_false', Bool.and_eq_true, Bool.or_eq_true, decide_eq_false_iff_not,
          decide_eq_true_eq, beq_iff_eq, beq_eq_false_iff_ne]
        rcases hf with hgt | ⟨hr, h5g⟩
        · exact ⟨⟨⟨⟨Or.inr (by omega), Or.inr (by omega)⟩, Or.inl (Or.inr (by omega))⟩, by omega⟩, by omega⟩
        · have hlti : k < 1028 + i := by omega
          exact ⟨⟨⟨⟨Or.inr (by omega), Or.inr (by omega)⟩, Or.inr ⟨h5g, hr⟩⟩, by omega⟩, by omega⟩
      · have hsig : sig2FK k = k := sig2FK_id_range k (Or.inr (Or.inr (Or.inr (by omega))))
        rw [hsig]
        simp only [isTickFreeFast, h1, h2, h3, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq, beq_iff_eq] at hf
        by_cases hswap : 2053 ≤ k + i
        · have hob : ob5SigK i k = 3081 - k := by unfold ob5SigK; rw [if_pos (by omega)]
          rw [hob]
          rcases hf with hlt | ⟨hr, h5g⟩
          · omega
          · have hsub : 3081 - k - 1029 = 2052 - k := by omega
            have hlti : 3081 - k < 1028 + i := by omega
            simp only [isTickUsedLogW, isLiveLogW, hsub, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
              Bool.not_eq_false', Bool.and_eq_true, Bool.or_eq_true, decide_eq_false_iff_not,
              decide_eq_true_eq, beq_iff_eq, beq_eq_false_iff_ne]
            exact ⟨⟨⟨⟨Or.inr (by omega), Or.inr (by omega)⟩, Or.inr ⟨h5g, hr⟩⟩, by omega⟩, by omega⟩
        · have hob : ob5SigK i k = k := by unfold ob5SigK; rw [if_neg (by omega)]
          rw [hob]
          simp only [isTickUsedLogW, isLiveLogW, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
            decide_eq_false_iff_not, beq_eq_false_iff_ne]
          exact ⟨⟨⟨⟨Or.inr (by omega), Or.inr (by omega)⟩, Or.inl (Or.inr (by omega))⟩, by omega⟩, by omega⟩

theorem isStageFreeFast_sound (t w k : Nat) (ht : 177 ≤ t ∧ t ≤ 439) (hw : w ≤ 161)
    (hk : inSubPoolAllK k = true) (hf : isStageFreeFast t w k = true) :
    isLiveLogW t w (ob5SigK (t - 1) (sig2FK k)) = false := by
  simp only [inSubPoolAllK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hk
  by_cases h1 : k < 931
  · have hsig : sig2FK k = k := sig2FK_id_range k (Or.inr (Or.inl (by omega)))
    have hob : ob5SigK (t - 1) k = k := by unfold ob5SigK; rw [if_neg (by omega)]
    rw [hsig, hob]
    simp only [isStageFreeFast, h1, ↓reduceIte, decide_eq_true_eq] at hf
    simp only [isLiveLogW, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨⟨Or.inr (by omega), Or.inr (by omega)⟩, Or.inl (Or.inl (by omega))⟩
  · by_cases h2 : k < 1028
    · by_cases h931 : k = 931
      · subst h931
        have hsig : sig2FK 931 = 1284 := by decide
        have hob : ob5SigK (t - 1) 1284 = 1284 := by unfold ob5SigK; rw [if_neg (by omega)]
        rw [hsig, hob]
        simp only [isStageFreeFast, show ¬(931 < 931) by omega, show 931 < 1028 by omega,
          beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hf
        simp only [isLiveLogW, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        exact ⟨⟨Or.inr (by omega), Or.inr (by omega)⟩, Or.inl (Or.inr (by omega))⟩
      · have hsig : sig2FK k = 1373 - k := sig2FK_bswap_range k (Or.inr (by omega))
        have hob : ob5SigK (t - 1) (1373 - k) = 1373 - k := by unfold ob5SigK; rw [if_neg (by omega)]
        rw [hsig, hob]
        have h931f : (k == 931) = false := beq_false_of_ne h931
        simp only [isStageFreeFast, h1, h2, h931f, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hf
        simp only [isLiveLogW, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        exact ⟨⟨Or.inr (by omega), Or.inl (by omega)⟩, Or.inl (Or.inl (by omega))⟩
    · by_cases h3 : k < 1284
      · have hsig : sig2FK k = k := sig2FK_id_range k (Or.inr (Or.inr (Or.inl (by omega))))
        have hob : ob5SigK (t - 1) k = k := by unfold ob5SigK; rw [if_neg (by omega)]
        rw [hsig, hob]
        simp only [isStageFreeFast, h1, h2, h3, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq, beq_iff_eq] at hf
        simp only [isLiveLogW, Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_false',
          Bool.and_eq_true, Bool.or_eq_true, decide_eq_false_iff_not, decide_eq_true_eq, beq_iff_eq]
        rcases hf with hge | ⟨hr, h5g⟩
        · exact ⟨⟨Or.inr (by omega), Or.inr (by omega)⟩, Or.inl (Or.inr (by omega))⟩
        · exact ⟨⟨Or.inr (by omega), Or.inr (by omega)⟩, Or.inr ⟨h5g, hr⟩⟩
      · have hsig : sig2FK k = k := sig2FK_id_range k (Or.inr (Or.inr (Or.inr (by omega))))
        rw [hsig]
        simp only [isStageFreeFast, h1, h2, h3, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq, beq_iff_eq] at hf
        by_cases hswap : 2053 ≤ k + (t - 1)
        · have hob : ob5SigK (t - 1) k = 3081 - k := by unfold ob5SigK; rw [if_pos (by omega)]
          rw [hob]
          rcases hf with hle | ⟨hr, h5g⟩
          · omega
          · have hsub : 3081 - k - 1029 = 2052 - k := by omega
            simp only [isLiveLogW, hsub, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
              Bool.not_eq_false', Bool.and_eq_true, Bool.or_eq_true, decide_eq_false_iff_not,
              decide_eq_true_eq, beq_iff_eq]
            exact ⟨⟨Or.inr (by omega), Or.inr (by omega)⟩, Or.inr ⟨h5g, hr⟩⟩
        · have hob : ob5SigK (t - 1) k = k := by unfold ob5SigK; rw [if_neg (by omega)]
          rw [hob]
          simp only [isLiveLogW, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
          exact ⟨⟨Or.inr (by omega), Or.inr (by omega)⟩, Or.inl (Or.inr (by omega))⟩

-- ── Phase-wide monotone bound for `pmRK 0..3` (replaces 262 × 256 per-tick checks!) ──

def phaseMonoOk (lo hi w_lo max_iw k : Nat) : Bool :=
  if k < 931 then 770 + w_lo ≤ k
  else if k < 1028 then k != 931 && max_iw < 1373 - k
  else if k < 1284 then
    1028 + hi < k || (let d := k - 1029; let r := d % 5; (r == 2 || r == 4) && 5 * (d / 5) + 6 < lo)
  else
    k + hi < 2053 || (let d := 2052 - k; let r := d % 5; (r == 2 || r == 4) && 5 * (d / 5) + 6 < lo)

private theorem phaseMonoOk_imp_tick (lo hi w_lo max_iw i w k : Nat)
    (hi_lo : lo ≤ i) (hi_hi : i ≤ hi) (hw : w ≤ w_lo) (hiw : i + w ≤ max_iw)
    (hm : phaseMonoOk lo hi w_lo max_iw k = true) :
    isTickFreeFast i w k = true := by
  unfold phaseMonoOk at hm; unfold isTickFreeFast
  split_ifs at hm ⊢
  · simp only [decide_eq_true_eq] at hm ⊢; omega
  · simp only [Bool.and_eq_true, bne_iff_ne] at hm; simp only [beq_iff_eq] at *; omega
  · simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hm ⊢; omega
  · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm ⊢
    rcases hm with h | ⟨hr, h5⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨hr, by omega⟩
  · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm ⊢
    rcases hm with h | ⟨hr, h5⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨hr, by omega⟩

private theorem phaseMonoOk_imp_stage (lo hi w_lo max_iw t w k : Nat)
    (ht_lo : lo ≤ t) (ht_hi : t ≤ hi + 1) (hw : w ≤ w_lo) (htw : t + w ≤ max_iw + 1)
    (hm : phaseMonoOk lo hi w_lo max_iw k = true) :
    isStageFreeFast t w k = true := by
  unfold phaseMonoOk at hm; unfold isStageFreeFast
  split_ifs at hm ⊢
  · simp only [decide_eq_true_eq] at hm ⊢; omega
  · simp only [Bool.and_eq_true, bne_iff_ne] at hm; simp only [beq_iff_eq] at *; omega
  · simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hm ⊢; omega
  · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm ⊢
    rcases hm with h | ⟨hr, h5⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨hr, by omega⟩
  · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm ⊢
    rcases hm with h | ⟨hr, h5⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨hr, by omega⟩

-- ── Fast lockstep same-index checker (O(256) instead of O(256²)) ──

def checkSameIdxFast (inB : Nat → Bool) : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => (!inB x || x == y) && checkSameIdxFast inB xs ys
  | _, _ => false

private theorem checkSameIdxFast_getElem (inB : Nat → Bool) :
    ∀ (a b : List Nat), checkSameIdxFast inB a b = true →
      a.length = b.length ∧
      ∀ (i : Nat) (hi : i < a.length) (hib : i < b.length), inB a[i] = true → a[i] = b[i]
  | [], [], _ => ⟨rfl, fun _ hi _ => nomatch hi⟩
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
    simp only [checkSameIdxFast, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    have ih := checkSameIdxFast_getElem inB xs ys h.2
    refine ⟨by simp [ih.1], fun i hi hib hbi => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hbi ⊢
      rcases h.1 with hf | heq
      · rw [hf] at hbi; cases hbi
      · exact heq
    | succ j =>
      simp only [List.getElem_cons_succ] at hbi ⊢
      exact ih.2 j (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hib) hbi

-- ── Combined single-pass cuccaroD sum + bound checker ──

def sumCuccaroChecked : List Nat → Option Nat
  | [] => some 0
  | i :: is =>
    let d := cuccaroD i
    if d + 2 ≤ Env460Walk.env460PostW i then
      (sumCuccaroChecked is).map (d + ·)
    else none

private theorem sumCuccaroChecked_sound : ∀ (l : List Nat) (s : Nat),
    sumCuccaroChecked l = some s →
    (∀ i ∈ l, cuccaroD i + 2 ≤ Env460Walk.env460PostW i) ∧ (l.map cuccaroD).sum = s
  | [], s, h => by
    simp only [sumCuccaroChecked, Option.some.injEq] at h
    exact ⟨(fun _ hm => nomatch hm), h⟩
  | i :: is, s, h => by
    dsimp only [sumCuccaroChecked] at h
    split_ifs at h with hle
    cases hrec : sumCuccaroChecked is with
    | none => rw [hrec] at h; cases h
    | some s' =>
      rw [hrec] at h
      simp only [Option.map_some, Option.some.injEq] at h
      have ih := sumCuccaroChecked_sound is s' hrec
      refine ⟨fun j hj => ?_, by simp [ih.2, h]⟩
      rcases List.mem_cons.mp hj with rfl | hjs
      · exact hle
      · exact ih.1 j hjs

-- ── Ultra-fast kernel-checked certificates (~10s total, <1 GB RAM) ──

def checkRPhase (phase : Nat) : Bool :=
  let r := pmRK phase
  let fp := freePoolK phase
  r.length == 256 &&
  nodup11 r &&
  r.all (fun k => inSubPoolAllK k && isInR phase k) &&
  (pool1065K.filter (isInR phase)).length == 256 &&
  !isInR phase (clean345K.getD 342 0) &&
  !isInR phase (phi449K (codec3IdK 5)) &&
  isStrictSorted fp &&
  fp.all (fun k => inSubPoolAllK k && !isInR phase k)

private theorem checkRPhase_0 : checkRPhase 0 = true := by decide +kernel
private theorem checkRPhase_1 : checkRPhase 1 = true := by decide +kernel
private theorem checkRPhase_2 : checkRPhase 2 = true := by decide +kernel
private theorem checkRPhase_3 : checkRPhase 3 = true := by decide +kernel

private theorem checkRPhase_true (phase : Nat) (hph : phase < 4) : checkRPhase phase = true := by
  match phase with
  | 0 => exact checkRPhase_0
  | 1 => exact checkRPhase_1
  | 2 => exact checkRPhase_2
  | 3 => exact checkRPhase_3
  | _ + 4 => omega

private theorem freePoolK_props (phase : Nat) (hph : phase < 4) :
    (freePoolK phase).Nodup ∧
    ∀ k ∈ freePoolK phase, inSubPoolAllK k = true ∧ isInR phase k = false := by
  have h := checkRPhase_true phase hph
  simp only [checkRPhase, Bool.and_eq_true] at h
  refine ⟨isStrictSorted_nodup _ h.1.2, fun k hk => ?_⟩
  have := List.all_eq_true.mp h.2 k hk
  simpa only [Bool.and_eq_true, Bool.not_eq_true'] using this

private theorem pmRK_subPool (phase : Nat) (hph : phase < 4) :
    ∀ k ∈ pmRK phase, inSubPoolAllK k = true ∧ isInR phase k = true := by
  have h := checkRPhase_true phase hph
  simp only [checkRPhase, Bool.and_eq_true] at h
  intro k hk
  simpa only [Bool.and_eq_true] using List.all_eq_true.mp h.1.1.1.1.1.2 k hk

theorem isInR_iff_mem (phase : Nat) (hph : phase < 4) {k : Nat} (hk : k ∈ pool1065K) :
    isInR phase k = true ↔ k ∈ pmRK phase := by
  have h := checkRPhase_true phase hph
  simp only [checkRPhase, Bool.and_eq_true, beq_iff_eq] at h
  have hr_len : (pmRK phase).length = 256 := h.1.1.1.1.1.1.1
  have hr_nd : (pmRK phase).Nodup := nodup11_true _ h.1.1.1.1.1.1.2
  have hL_len : (pool1065K.filter (isInR phase)).length = 256 := h.1.1.1.1.2
  have hpool_nd : pool1065K.Nodup := List.Nodup.of_map ECDSAAdd.Arithmetic.MappedCompressed.base pool1065_nodup
  have hL_nd : (pool1065K.filter (isInR phase)).Nodup := hpool_nd.filter _
  have hsub : (pmRK phase).toFinset ⊆ (pool1065K.filter (isInR phase)).toFinset := by
    intro x hx
    have hxr : x ∈ pmRK phase := List.mem_toFinset.mp hx
    have hp := pmRK_subPool phase hph x hxr
    exact List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨(mem_pool1065K_iff x).mpr (inSubPoolAllK_imp_inPool1065K x hp.1), hp.2⟩)
  have hcard : (pool1065K.filter (isInR phase)).toFinset.card ≤ (pmRK phase).toFinset.card := by
    rw [List.toFinset_card_of_nodup hr_nd, List.toFinset_card_of_nodup hL_nd, hr_len, hL_len]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hiff : k ∈ pmRK phase ↔ k ∈ pool1065K.filter (isInR phase) := by
    rw [← List.mem_toFinset, ← List.mem_toFinset, heq]
  rw [hiff, List.mem_filter]
  exact ⟨fun hin => ⟨hk, hin⟩, fun h2 => h2.2⟩

theorem pmRK_props (phase : Nat) (hph : phase < 4) :
    (pmRK phase).length = 256 ∧
    (pmRK phase).Nodup ∧
    (∀ k ∈ pmRK phase, inPool1065K k = true ∧ isInR phase k = true) ∧
    (∀ k ∈ pool1065K, isInR phase k = (pmRK phase).contains k) ∧
    isInR phase (clean345K.getD 342 0) = false ∧
    isInR phase (phi449K (codec3IdK 5)) = false := by
  have h := checkRPhase_true phase hph
  simp only [checkRPhase, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  refine ⟨h.1.1.1.1.1.1.1, nodup11_true _ h.1.1.1.1.1.1.2, fun k hk => ?_, fun k hk => ?_, h.1.1.1.2, h.1.1.2⟩
  · have hp := pmRK_subPool phase hph k hk
    exact ⟨inSubPoolAllK_imp_inPool1065K k hp.1, hp.2⟩
  · exact Bool.eq_iff_iff.mpr (by rw [List.contains_iff_mem]; exact isInR_iff_mem phase hph hk)

private theorem checkSameIdx_12 : checkSameIdxFast (isInR 1) pmR1K pmR2K = true := by decide +kernel
private theorem checkSameIdx_23 : checkSameIdxFast (isInR 2) pmR2K pmR3K = true := by decide +kernel
private theorem checkSameIdx_34 : checkSameIdxFast (isInR 3) pmR3K pmR4K = true := by decide +kernel

private theorem sameIdx_from_fast (phA phB : Nat) (hA : phA < 4) (hB : phB < 4)
    (hchk : checkSameIdxFast (isInR phB) (pmRK phA) (pmRK phB) = true) :
    ∀ x ∈ pmRK phA, ∀ y ∈ pmRK phB, x = y → (pmRK phA).idxOf x = (pmRK phB).idxOf y := by
  intro x hx y hy hxy; subst hxy
  have hge := checkSameIdxFast_getElem (isInR phB) (pmRK phA) (pmRK phB) hchk
  have hndB := (pmRK_props phB hB).2.1
  have hlt : (pmRK phA).idxOf x < (pmRK phA).length := List.idxOf_lt_length_of_mem hx
  have hax : (pmRK phA)[(pmRK phA).idxOf x] = x := List.getElem_idxOf hlt
  have hinB : isInR phB (pmRK phA)[(pmRK phA).idxOf x] = true := by
    rw [hax]; exact ((pmRK_props phB hB).2.2.1 x hy).2
  have hltB : (pmRK phA).idxOf x < (pmRK phB).length := by omega
  have hbx : (pmRK phB)[(pmRK phA).idxOf x]'hltB = x := (hge.2 _ hlt hltB hinB).symm.trans hax
  have hidx := List.Nodup.idxOf_getElem hndB ((pmRK phA).idxOf x) hltB
  rw [hbx] at hidx
  exact hidx.symm

theorem pmR_transitions_sameIdx :
    (∀ x ∈ pmR1K, ∀ y ∈ pmR2K, x = y → pmR1K.idxOf x = pmR2K.idxOf y) ∧
    (∀ x ∈ pmR2K, ∀ y ∈ pmR3K, x = y → pmR2K.idxOf x = pmR3K.idxOf y) ∧
    (∀ x ∈ pmR3K, ∀ y ∈ pmR4K, x = y → pmR3K.idxOf x = pmR4K.idxOf y) :=
  ⟨sameIdx_from_fast 0 1 (by decide) (by decide) checkSameIdx_12,
   sameIdx_from_fast 1 2 (by decide) (by decide) checkSameIdx_23,
   sameIdx_from_fast 2 3 (by decide) (by decide) checkSameIdx_34⟩

-- ── Phase-wide monotone + envelope certificates (~0.2s total) ──

def checkPhaseMono : Bool :=
  pmR1K.all (phaseMonoOk 177 281 161 397) &&
  pmR2K.all (phaseMonoOk 282 356 115 422) &&
  pmR3K.all (phaseMonoOk 357 396 65 437) &&
  pmR4K.all (phaseMonoOk 397 438 41 441) &&
  (List.range' 177 105).all (fun i => let w := env460StageWK i; w ≤ 161 && i + w ≤ 397) &&
  (List.range' 282 75).all (fun i => let w := env460StageWK i; w ≤ 115 && i + w ≤ 422) &&
  (List.range' 357 40).all (fun i => let w := env460StageWK i; w ≤ 65 && i + w ≤ 437) &&
  (List.range' 397 42).all (fun i => let w := env460StageWK i; w ≤ 41 && i + w ≤ 441) &&
  (env460StageWK 282 ≤ 161 && 282 + env460StageWK 282 ≤ 398) &&
  (env460StageWK 357 ≤ 115 && 357 + env460StageWK 357 ≤ 423) &&
  (env460StageWK 397 ≤ 65 && 397 + env460StageWK 397 ≤ 438) &&
  (env460StageWK 439 ≤ 41 && 439 + env460StageWK 439 ≤ 442)

private theorem checkPhaseMono_true : checkPhaseMono = true := by decide +kernel

private theorem stageW_le_161 (t : Nat) (ht : 177 ≤ t ∧ t ≤ 439) : env460StageWK t ≤ 161 := by
  have h := checkPhaseMono_true
  simp only [checkPhaseMono, Bool.and_eq_true, decide_eq_true_eq] at h
  by_cases h0 : t < 282
  · exact (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp h.1.1.1.1.1.1.1.2 t (List.mem_range'_1.mpr ⟨by omega, by omega⟩))).1 |> of_decide_eq_true
  · by_cases h1 : t < 357
    · have := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp h.1.1.1.1.1.1.2 t (List.mem_range'_1.mpr ⟨by omega, by omega⟩))).1 |> of_decide_eq_true
      omega
    · by_cases h2 : t < 397
      · have := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp h.1.1.1.1.1.2 t (List.mem_range'_1.mpr ⟨by omega, by omega⟩))).1 |> of_decide_eq_true
        omega
      · by_cases h3 : t < 439
        · have := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp h.1.1.1.1.2 t (List.mem_range'_1.mpr ⟨by omega, by omega⟩))).1 |> of_decide_eq_true
          omega
        · have ht439 : t = 439 := by omega
          subst ht439; omega

private theorem pmR_phase_free_tick (i : Nat) (hi : 177 ≤ i ∧ i < 439) (k : Nat) (hk : k ∈ pmRK (pmPhase i)) :
    isTickUsedLog i (ob5SigK i (sig2FK k)) = false ∧
    isLiveLog i (ob5SigK (i - 1) (sig2FK k)) = false := by
  have h := checkPhaseMono_true
  simp only [checkPhaseMono, Bool.and_eq_true, decide_eq_true_eq] at h
  have hw161 := stageW_le_161 i ⟨hi.1, by omega⟩
  unfold isTickUsedLog isLiveLog
  by_cases h0 : i ≤ 281
  · have hph : pmPhase i = 0 := by simp [pmPhase, h0]
    rw [hph] at hk
    have hsp := (pmRK_subPool 0 (by decide) k hk).1
    have hwb := List.all_eq_true.mp h.1.1.1.1.1.1.1.2 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwb
    have hm := List.all_eq_true.mp h.1.1.1.1.1.1.1.1.1.1.1 k hk
    exact ⟨isTickFreeFast_sound i _ k hi hw161 hsp (phaseMonoOk_imp_tick 177 281 161 397 i _ k (by omega) h0 hwb.1 hwb.2 hm),
      isStageFreeFast_sound i _ k ⟨hi.1, by omega⟩ hw161 hsp (phaseMonoOk_imp_stage 177 281 161 397 i _ k (by omega) (by omega) hwb.1 (by omega) hm)⟩
  · by_cases h1 : i ≤ 356
    · have hph : pmPhase i = 1 := by simp [pmPhase, h0, h1]
      rw [hph] at hk
      have hsp := (pmRK_subPool 1 (by decide) k hk).1
      have hwb := List.all_eq_true.mp h.1.1.1.1.1.1.2 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwb
      have hm := List.all_eq_true.mp h.1.1.1.1.1.1.1.1.1.1.2 k hk
      exact ⟨isTickFreeFast_sound i _ k hi hw161 hsp (phaseMonoOk_imp_tick 282 356 115 422 i _ k (by omega) h1 hwb.1 hwb.2 hm),
        isStageFreeFast_sound i _ k ⟨hi.1, by omega⟩ hw161 hsp (phaseMonoOk_imp_stage 282 356 115 422 i _ k (by omega) (by omega) hwb.1 (by omega) hm)⟩
    · by_cases h2 : i ≤ 396
      · have hph : pmPhase i = 2 := by simp [pmPhase, h0, h1, h2]
        rw [hph] at hk
        have hsp := (pmRK_subPool 2 (by decide) k hk).1
        have hwb := List.all_eq_true.mp h.1.1.1.1.1.2 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hwb
        have hm := List.all_eq_true.mp h.1.1.1.1.1.1.1.1.1.2 k hk
        exact ⟨isTickFreeFast_sound i _ k hi hw161 hsp (phaseMonoOk_imp_tick 357 396 65 437 i _ k (by omega) h2 hwb.1 hwb.2 hm),
          isStageFreeFast_sound i _ k ⟨hi.1, by omega⟩ hw161 hsp (phaseMonoOk_imp_stage 357 396 65 437 i _ k (by omega) (by omega) hwb.1 (by omega) hm)⟩
      · have hph : pmPhase i = 3 := by simp [pmPhase, h0, h1, h2]
        rw [hph] at hk
        have hsp := (pmRK_subPool 3 (by decide) k hk).1
        have hwb := List.all_eq_true.mp h.1.1.1.1.2 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hwb
        have hm := List.all_eq_true.mp h.1.1.1.1.1.1.1.1.2 k hk
        exact ⟨isTickFreeFast_sound i _ k hi hw161 hsp (phaseMonoOk_imp_tick 397 438 41 441 i _ k (by omega) (by omega) hwb.1 hwb.2 hm),
          isStageFreeFast_sound i _ k ⟨hi.1, by omega⟩ hw161 hsp (phaseMonoOk_imp_stage 397 438 41 441 i _ k (by omega) (by omega) hwb.1 (by omega) hm)⟩

private theorem pmR_phase_free_next (i : Nat) (hi : 177 ≤ i ∧ i < 439) (k : Nat) (hk : k ∈ pmRK (pmPhase i)) :
    isLiveLog (i + 1) (ob5SigK i (sig2FK k)) = false := by
  have h := checkPhaseMono_true
  simp only [checkPhaseMono, Bool.and_eq_true, decide_eq_true_eq] at h
  have hw161 := stageW_le_161 (i + 1) ⟨by omega, by omega⟩
  have hsub : i + 1 - 1 = i := by omega
  unfold isLiveLog; rw [← hsub]
  by_cases h0 : i ≤ 281
  · have hph : pmPhase i = 0 := by simp [pmPhase, h0]
    rw [hph] at hk
    have hsp := (pmRK_subPool 0 (by decide) k hk).1
    have hm := List.all_eq_true.mp h.1.1.1.1.1.1.1.1.1.1.1 k hk
    have hwb : env460StageWK (i + 1) ≤ 161 ∧ (i + 1) + env460StageWK (i + 1) ≤ 398 := by
      by_cases he : i = 281
      · subst he; exact h.1.1.1.2
      · have h1 := List.all_eq_true.mp h.1.1.1.1.1.1.1.2 (i + 1) (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; omega
    exact isStageFreeFast_sound (i + 1) _ k ⟨by omega, by omega⟩ hw161 hsp
      (phaseMonoOk_imp_stage 177 281 161 397 (i + 1) _ k (by omega) (by omega) hwb.1 hwb.2 hm)
  · by_cases h1 : i ≤ 356
    · have hph : pmPhase i = 1 := by simp [pmPhase, h0, h1]
      rw [hph] at hk
      have hsp := (pmRK_subPool 1 (by decide) k hk).1
      have hm := List.all_eq_true.mp h.1.1.1.1.1.1.1.1.1.1.2 k hk
      have hwb : env460StageWK (i + 1) ≤ 115 ∧ (i + 1) + env460StageWK (i + 1) ≤ 423 := by
        by_cases he : i = 356
        · subst he; exact h.1.1.2
        · have h2 := List.all_eq_true.mp h.1.1.1.1.1.1.2 (i + 1) (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h2; omega
      exact isStageFreeFast_sound (i + 1) _ k ⟨by omega, by omega⟩ hw161 hsp
        (phaseMonoOk_imp_stage 282 356 115 422 (i + 1) _ k (by omega) (by omega) hwb.1 hwb.2 hm)
    · by_cases h2 : i ≤ 396
      · have hph : pmPhase i = 2 := by simp [pmPhase, h0, h1, h2]
        rw [hph] at hk
        have hsp := (pmRK_subPool 2 (by decide) k hk).1
        have hm := List.all_eq_true.mp h.1.1.1.1.1.1.1.1.1.2 k hk
        have hwb : env460StageWK (i + 1) ≤ 65 ∧ (i + 1) + env460StageWK (i + 1) ≤ 438 := by
          by_cases he : i = 396
          · subst he; exact h.1.2
          · have h3 := List.all_eq_true.mp h.1.1.1.1.1.2 (i + 1) (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h3; omega
        exact isStageFreeFast_sound (i + 1) _ k ⟨by omega, by omega⟩ hw161 hsp
          (phaseMonoOk_imp_stage 357 396 65 437 (i + 1) _ k (by omega) (by omega) hwb.1 hwb.2 hm)
      · have hph : pmPhase i = 3 := by simp [pmPhase, h0, h1, h2]
        rw [hph] at hk
        have hsp := (pmRK_subPool 3 (by decide) k hk).1
        have hm := List.all_eq_true.mp h.1.1.1.1.1.1.1.1.2 k hk
        have hwb : env460StageWK (i + 1) ≤ 41 ∧ (i + 1) + env460StageWK (i + 1) ≤ 442 := by
          by_cases he : i = 438
          · subst he; exact h.2
          · have h4 := List.all_eq_true.mp h.1.1.1.1.2 (i + 1) (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h4; omega
        exact isStageFreeFast_sound (i + 1) _ k ⟨by omega, by omega⟩ hw161 hsp
          (phaseMonoOk_imp_stage 397 438 41 441 (i + 1) _ k (by omega) (by omega) hwb.1 hwb.2 hm)

-- ── Single-pass cuccaroD sum + bound certificate (~3s total) ──

private theorem cuccaro_c0 : sumCuccaroChecked (List.range' 177 50) = some 0 := by decide +kernel
private theorem cuccaro_c1 : sumCuccaroChecked (List.range' 227 30) = some 552 := by decide +kernel
private theorem cuccaro_c2 : sumCuccaroChecked (List.range' 257 30) = some 645 := by decide +kernel
private theorem cuccaro_c3 : sumCuccaroChecked (List.range' 287 50) = some 0 := by decide +kernel
private theorem cuccaro_c4 : sumCuccaroChecked (List.range' 337 50) = some 0 := by decide +kernel
private theorem cuccaro_c5 : sumCuccaroChecked (List.range' 387 52) = some 0 := by decide +kernel

private theorem range'_sum_split (f : Nat → Nat) (a m n : Nat) :
    ((List.range' a (m + n)).map f).sum = ((List.range' a m).map f).sum + ((List.range' (a + m) n).map f).sum := by
  have h : List.range' a (m + n) = List.range' a m ++ List.range' (a + m) n := by
    simpa [Nat.one_mul] using (List.range'_append (s := a) (m := m) (n := n) (step := 1)).symm
  rw [h, List.map_append, List.sum_append]

theorem cuccaroD_sum_eq : ((List.range' 177 262).map cuccaroD).sum = 1197 := by
  have h0 := (sumCuccaroChecked_sound _ _ cuccaro_c0).2
  have h1 := (sumCuccaroChecked_sound _ _ cuccaro_c1).2
  have h2 := (sumCuccaroChecked_sound _ _ cuccaro_c2).2
  have h3 := (sumCuccaroChecked_sound _ _ cuccaro_c3).2
  have h4 := (sumCuccaroChecked_sound _ _ cuccaro_c4).2
  have h5 := (sumCuccaroChecked_sound _ _ cuccaro_c5).2
  rw [show (262 : Nat) = 50 + 212 by rfl, range'_sum_split, h0]
  rw [show (212 : Nat) = 30 + 182 by rfl, range'_sum_split, h1]
  rw [show (182 : Nat) = 30 + 152 by rfl, range'_sum_split, h2]
  rw [show (152 : Nat) = 50 + 102 by rfl, range'_sum_split, h3]
  rw [show (102 : Nat) = 50 + 52 by rfl, range'_sum_split, h4, h5]

private theorem cuccaroD_bound_all : ∀ i ∈ List.range' 177 262, cuccaroD i + 2 ≤ Env460Walk.env460PostW i := by
  intro i hi
  have hb := List.mem_range'_1.mp hi
  by_cases h0 : i < 227
  · exact (sumCuccaroChecked_sound _ _ cuccaro_c0).1 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · by_cases h1 : i < 257
    · exact (sumCuccaroChecked_sound _ _ cuccaro_c1).1 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    · by_cases h2 : i < 287
      · exact (sumCuccaroChecked_sound _ _ cuccaro_c2).1 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
      · by_cases h3 : i < 337
        · exact (sumCuccaroChecked_sound _ _ cuccaro_c3).1 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
        · by_cases h4 : i < 387
          · exact (sumCuccaroChecked_sound _ _ cuccaro_c4).1 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
          · exact (sumCuccaroChecked_sound _ _ cuccaro_c5).1 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

-- ── Pure arithmetic proof of `inClean345K k = true → k ∈ clean345K` (0 decide+kernel!) ──

private theorem inClean345K_imp_mem_clean345K (k : Nat) (hk : inClean345K k = true) : k ∈ clean345K := by
  simp only [inClean345K, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hk
  simp only [clean345K, List.mem_append, List.mem_range'_1, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  rcases hk with ((h1 | h2) | h3) | ⟨⟨hl_lo, hl_hi⟩, hmod⟩
  · exact Or.inl (Or.inl (Or.inl ⟨h1.1, by omega⟩))
  · exact Or.inl (Or.inl (Or.inr ⟨h2.1, by omega⟩))
  · exact Or.inl (Or.inr ⟨h3.1, by omega⟩)
  · right
    set l := phi449InvK k
    refine ⟨(l - 1029) / 5, ⟨by omega, by omega⟩, ?_⟩
    have hinv : phi449K l = k := by
      have h1 : phi449 (phi449Inv (ECDSAAdd.Arithmetic.MappedCompressed.base k)) = ECDSAAdd.Arithmetic.MappedCompressed.base k :=
        phi449_right_inv (ECDSAAdd.Arithmetic.MappedCompressed.base k)
      rw [phi449Inv_base, phi449_base] at h1
      exact ECDSAAdd.Arithmetic.MappedCompressed.base_injective h1
    rcases hmod with h2 | h4
    · left; rw [show 1029 + 5 * ((l - 1029) / 5) + 2 = l by omega]; exact hinv.symm
    · right; rw [show 1029 + 5 * ((l - 1029) / 5) + 4 = l by omega]; exact hinv.symm

-- ── Tiny base + fused + extra certificates (~2s total) ──

def checkLayoutBase : Bool :=
  let c342 := clean345K.getD 342 0
  let c3_5 := phi449K (codec3IdK 5)
  let w177 := env460StageWK 177
  pmR4K.all inClean345K &&
  pmRemC345K.length == 87 &&
  nodup11 pmRemC345K &&
  pmRemC345K.all (fun k => inClean345K k && !isInR 3 k) &&
  pmRemC345K.getD 86 0 == c342 &&
  work177K.length == 129 &&
  !isLiveLogW 177 w177 (ob5SigK 176 (sig2FK c342)) &&
  !isLiveLogW 177 w177 (ob5SigK 176 (sig2FK c3_5))

private theorem checkLayoutBase_true : checkLayoutBase = true := by decide +kernel

theorem pmR4_rem_sub_clean345K :
    pmR4K.all clean345K.contains = true ∧ pmRemC345K.all clean345K.contains = true := by
  have h := checkLayoutBase_true
  simp only [checkLayoutBase, Bool.and_eq_true] at h
  refine ⟨List.all_eq_true.mpr fun k hk => List.contains_iff_mem.mpr (inClean345K_imp_mem_clean345K k (List.all_eq_true.mp h.1.1.1.1.1.1.1 k hk)),
    List.all_eq_true.mpr fun k hk => List.contains_iff_mem.mpr (inClean345K_imp_mem_clean345K k (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp h.1.1.1.1.2 k hk)).1)⟩

def checkFusedOne (g : Nat) : Bool :=
  let ph := pmPhase (5 * g + 5)
  let w := env460StageWK (5 * g + 6)
  let need := if g ≤ 46 then 129 else 86
  (workFusedK g).length == need &&
  (List.range 10).all (fun r =>
    let l := if r % 2 == 0 then 5 * g + 1 + r / 2 else 1028 + 5 * g + 1 + r / 2
    let p := phi449K l
    sig2FK (ob5SigK (5 * g + 5) l) == p && isLiveLogW (5 * g + 6) w l && !isInR ph p && inPool1065K p)

private theorem checkFused_all_b : (List.range' 35 36).all checkFusedOne = true := by decide +kernel

def checkExtraBase : Bool :=
  let s177 := env460StageWK 177
  (List.range 35).all (fun g =>
    (List.finRange 10).all (fun r =>
      let k := groupMapK g r
      !isInR 0 k &&
      (r.val == 5 || r.val == 9 ||
        (sig2FK (ob5SigK 176 (historyIdK (5 * g + 1) r)) == phi449K (historyIdK (5 * g + 1) r) &&
         isLiveLogW 177 s177 (historyIdK (5 * g + 1) r))))) &&
  (List.range' 71 16).all (fun g =>
    (List.finRange 10).all (fun r =>
      let k := groupMapK g r
      !isInR 3 k && (r.val == 5 || !inClean345K k))) &&
  (List.finRange 6).all (fun r =>
    let k := codec3MapK r
    !isInR 3 k && !inClean345K k) &&
  !isInR 3 (phi449K 438) && !isInR 3 (phi449K 439) && !isInR 3 (phi449K 770) &&
  (List.range 52).all (fun j =>
    let i := 181 + 5 * j
    (List.finRange 10).all (fun r =>
      let p := sig2FK (ob5SigK i (historyIdK (i - 5) r))
      inPool1065K p && !isInR (pmPhase i) p))

private theorem checkExtraBase_true : checkExtraBase = true := by decide +kernel

-- ── Pure arithmetic proof of `inPool1065K (sig2FK (ob5SigK i l)) = true` on tick ranges (0 decide+kernel!) ──

private theorem inPool1065K_sig2FK_low (l : Nat) (hl1 : 1 ≤ l) (hl2 : l ≤ 441) :
    inPool1065K (sig2FK l) = true := by
  by_cases h1 : l ≤ 273
  · rw [sig2FK_id_range l (Or.inl ⟨hl1, h1⟩)]
    simp only [inPool1065K, Bool.or_eq_true, decide_eq_true_eq]; omega
  · by_cases h2 : l = 274
    · subst h2; decide
    · by_cases h3 : l = 275
      · subst h3; decide
      · by_cases h4 : l ≤ 345
        · have hh : hSwapK 35 l = 1029 + 5 * ((l - 276) / 2) + (if (l - 276) % 2 = 0 then 2 else 4) := by
            unfold hSwapK; rw [if_pos (by omega)]
          set m := hSwapK 35 l
          have hm : 1031 ≤ m ∧ m ≤ 1203 := by rw [hh]; split_ifs <;> omega
          have hsig : sig2FK l = m := by
            unfold sig2FK
            rw [bSwapK_id m (by omega) (by omega),
                aSwapK_id m (by omega) (by omega) (by omega) (by omega),
                cSwapK_id m (by omega) (by omega)]
          rw [hsig]; simp only [inPool1065K, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega
        · rw [sig2FK_bswap_range l (Or.inl (by omega))]
          simp only [inPool1065K, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega

private theorem inPool1065K_tick_low (i l : Nat) (hi : 177 ≤ i ∧ i < 439)
    (hl : i ≤ l ∧ l ≤ i + env460StageWK i) : inPool1065K (sig2FK (ob5SigK i l)) = true := by
  have hiw : i + env460StageWK i ≤ 441 := by
    have h := checkPhaseMono_true
    simp only [checkPhaseMono, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases h0 : i < 282
    · have := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp h.1.1.1.1.1.1.1.2 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩))).2 |> of_decide_eq_true; omega
    · by_cases h1 : i < 357
      · have := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp h.1.1.1.1.1.1.2 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩))).2 |> of_decide_eq_true; omega
      · by_cases h2 : i < 397
        · have := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp h.1.1.1.1.1.2 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩))).2 |> of_decide_eq_true; omega
        · have := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp h.1.1.1.1.2 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩))).2 |> of_decide_eq_true; omega
  have hob : ob5SigK i l = l := by unfold ob5SigK; rw [if_neg (by omega)]
  rw [hob]
  exact inPool1065K_sig2FK_low l (by omega) (by omega)

private theorem inPool1065K_tick_b (i l : Nat) (hi : 177 ≤ i ∧ i < 439)
    (hl : 770 ≤ l ∧ l < 770 + env460StageWK i) : inPool1065K (sig2FK (ob5SigK i l)) = true := by
  have hw := stageW_le_161 i ⟨hi.1, by omega⟩
  have hob : ob5SigK i l = l := by unfold ob5SigK; rw [if_neg (by omega)]
  rw [hob, sig2FK_id_range l (Or.inr (Or.inl (by omega)))]
  simp only [inPool1065K, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega

private theorem inPool1065K_tick_hist (i l : Nat) (hi : 177 ≤ i ∧ i < 439)
    (hl : 1204 ≤ l ∧ l ≤ 1028 + i) : inPool1065K (sig2FK (ob5SigK i l)) = true := by
  by_cases h1285 : l < 1285
  · have hob : ob5SigK i l = l := by unfold ob5SigK; rw [if_neg (by omega)]
    rw [hob]
    by_cases h1284 : l = 1284
    · subst h1284; decide
    · rw [sig2FK_id_range l (Or.inr (Or.inr (Or.inl (by omega))))]
      simp only [inPool1065K, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega
  · have hob : ob5SigK i l = 3081 - l := by unfold ob5SigK; rw [if_pos (by omega)]
    rw [hob, sig2FK_id_range (3081 - l) (Or.inr (Or.inr (Or.inr (by omega))))]
    simp only [inPool1065K, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega

end ShorECDLP.Entrant.PMFusedWalk.WR2ATwoStage
end

namespace ShorECDLP.Entrant.PMFusedWalk
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Baselines ECDSAAdd.Frontier
open MappedCompressed ECDSAAdd.Secp256k1 DirectSkywalk
open ShorECDLP.Entrant.YBlinding
open ShorECDLP.Entrant.PMFused
open ShorECDLP.Entrant.PMFusedCells
open ShorECDLP.Entrant.PMFusedDouble
open ShorECDLP.Entrant.PMFusedStep1
open ShorECDLP.Entrant.Env460Walk
noncomputable section

attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1024
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false

/-!
WR 2A Part 3: Coupled `envTickFPhys` / `envTickRPhys`, fast Layout Certificate,
and Two-Stage Checkpointed + Fused `pmDiv460V2` & `pmMul460V2`!
-/

namespace WR2ATwoStage
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Frontier.W ECDSAAdd.Frontier.W.ReverseCarry

/-- Map a physical-wire-renaming `f` onto a `NarrowSignedRecordLayout`. -/
def renameRecordLayout (f : Wire → Wire) (L : NarrowSignedRecordLayout) : NarrowSignedRecordLayout :=
  { xlo := L.xlo.map f, ylo := L.ylo.map f, sx := f L.sx, sy := f L.sy, q := f L.q,
    xhigh := L.xhigh.map f, yhigh := L.yhigh.map f,
    carryLow := L.carryLow.map f, carryHigh := L.carryHigh.map f }

/-- Physical tick `i` (`177 ≤ i < 439`) forward program using explicit physical carry list `c`
    of length `postW i - 1 - d` and `d` Cuccaro bits (identical to `renameProgram f (envTickF ... i)`
    on all non-carry wires!). -/
def envTickFPhys (E : EnvWidths) (base : Nat → Wire) (f : Wire → Wire) (i d : Nat) (c : List Wire) : Program :=
  let L := envTickLayout E base i
  let n := E.postW i
  let rL := renameRecordLayout f (narrowSkywalkRecordLayout L n)
  if E.postW i < E.preW i then
    renameProgram f (W.repairedRoute L ++ skywalkSignedHalf L.aSign L.ext) ++
      WR2AHybrid.narrowSignedRecordHybrid d rL c n ++
      renameProgram f ([Instr.CX L.previous L.a0] ++ envTickCleanup E base i)
  else
    renameProgram f (skywalkRoute L.a0 L.b0 L.ah L.bh ++ skywalkSignedHalf L.aSign L.ext) ++
      WR2AHybrid.narrowSignedRecordHybrid d rL c n ++
      renameProgram f ([Instr.CX L.previous L.a0] ++ envTickCleanup E base i)

/-- Physical tick `i` (`177 ≤ i < 439`) reverse program using explicit physical carry list `c`
    of length `postW i - 1 - d` and `d` Cuccaro bits (identical to `renameProgram f (envTickR ... i)`
    on all non-carry wires!). -/
def envTickRPhys (E : EnvWidths) (base : Nat → Wire) (f : Wire → Wire) (i d : Nat) (c : List Wire) : Program :=
  let L := envTickLayout E base i
  let n := E.postW i
  let rL := renameRecordLayout f (narrowSkywalkRecordLayout L n)
  if E.postW i < E.preW i ∧ E.postW i < (if E.S = 512 then 512 - i else E.S - i + 1) then
    renameProgram f (envTickExpand E base i ++ [Instr.CX L.previous L.a0]) ++
      WR2AHybrid.narrowReceiverHybrid d rL c n ++
      renameProgram f (skywalkSignedHalf L.aSign L.ext ++ [Instr.CX L.a0 L.b0, Instr.CX L.a0 L.previous] ++
        W.repairedSwap L ++ [Instr.CX L.a0 L.previous])
  else
    renameProgram f (envTickExpand E base i ++ [Instr.CX L.previous L.a0]) ++
      WR2AHybrid.narrowReceiverHybrid d rL c n ++
      renameProgram f (skywalkSignedHalf L.aSign L.ext ++ [Instr.CX L.a0 L.b0] ++ swapRegisters L.a0 L.ah L.bh)

/-- Master coupling theorem for `addInPlaceHybrid`: given ANY two states `sP` (physical) and `sI` (ideal)
    that agree on `cin :: (x ++ y)`, with `cP` clean in `sP` and `cI` clean in `sI`,
    `addInPlaceHybrid d x y cP cin` on `sP` produces the EXACT SAME result on `cin :: (x ++ y)`
    as `addInPlace x y cI cin` on `sI`, preserves all wires outside `y` in `sP`, and keeps `cP` clean! -/
theorem addInPlaceHybrid_coupled (d : Nat) (x y cP cI : List Wire) (cin : Wire)
    (hx : x.length = y.length) (hd : d + 1 ≤ y.length)
    (hcP : cP.length + 1 + d = y.length) (hcI : cI.length + 1 = y.length)
    (hndP : (cin :: (x ++ y ++ cP)).Nodup) (hndI : (cin :: (x ++ y ++ cI)).Nodup)
    (sP sI : State) (mP mI : List Bool)
    (hclP : ∀ w ∈ cP, sP.basis w = false) (hclI : ∀ w ∈ cI, sI.basis w = false)
    (hagr : ∀ w ∈ cin :: (x ++ y), sP.basis w = sI.basis w) :
    let rP := run (WR2AHybrid.addInPlaceHybrid d x y cP cin) mP sP
    let rI := run (addInPlace x y cI cin) mI sI
    rP.phase = sP.phase ∧ rI.phase = sI.phase ∧
    (∀ w ∈ cin :: (x ++ y), rP.basis w = rI.basis w) ∧
    (∀ q, q ∉ y → rP.basis q = sP.basis q) := by
  have hP := WR2AHybrid.addInPlaceHybrid_correct d x y cP cin hndP hx hd hcP sP mP hclP
  have hI := addInPlace_correct x y cI cin hndI hx hcI sI mI hclI
  have hrx : ECDSAAdd.regValue x sP.basis = ECDSAAdd.regValue x sI.basis :=
    ECDSAAdd.Arithmetic.regValue_congr x _ _ (fun w hw => hagr w (by simp [hw]))
  have hry : ECDSAAdd.regValue y sP.basis = ECDSAAdd.regValue y sI.basis :=
    ECDSAAdd.Arithmetic.regValue_congr y _ _ (fun w hw => hagr w (by simp [hw]))
  have hcin : sP.basis cin = sI.basis cin := hagr cin List.mem_cons_self
  have hy_nd : y.Nodup := by
    have hcnt := List.nodup_iff_count.mp hndP
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hrv_eq : ECDSAAdd.regValue y (run (WR2AHybrid.addInPlaceHybrid d x y cP cin) mP sP).basis =
      ECDSAAdd.regValue y (run (addInPlace x y cI cin) mI sI).basis := by
    rw [hP.2.1, hI.2.2, hrx, hry, hcin]
  refine ⟨hP.1, hI.1, ?_, hP.2.2⟩
  intro w hw
  by_cases hwy : w ∈ y
  · exact regValue_inj_local y hy_nd _ _ hrv_eq w hwy
  · rw [hP.2.2 w hwy, hI.2.1 w hwy]; exact hagr w hw

end WR2ATwoStage

namespace WR2ATwoStage
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Frontier.W ECDSAAdd.Frontier.W.ReverseCarry

/-- Generic single-tick forward division cell supporting BOTH 2-chunk (`use2 = true`, `work.length = 129`, `ck2 = ck - 1`)
    and 3-chunk (`use2 = false`, `work.length = 86`, `ck`) on arbitrary physical register `rReg` and clean `work`. -/
def pmDivTickW (use2 : Bool) (ck fk fw : Nat) (yReg rReg work : List Wire) (t : Nat) (gW sW : Wire) : Program :=
  if t = 0 then []
  else if t = 1 then
    pmStep1Div gW sW yReg rReg (work.take 84) (work.getD 84 0) (work.getD 85 0)
  else if use2 then
    [Instr.X gW] ++
    WR2ATwoChunk.pmAddHalve2 (ck - 1) (pmDivTickFK fk t) (pmDivTickFW fw t) gW yReg rReg (work.take 123)
      (work.getD 123 0) (work.getD 124 0) (work.getD 125 0) (work.getD 126 0) (work.getD 127 0) (work.getD 128 0) ++
    [Instr.X gW] ++ (if t = 438 then [] else swapRegisters sW rReg yReg)
  else
    [Instr.X gW] ++
    pmAddHalve (pmDivTickCK ck t) (pmDivTickFK fk t) (pmDivTickFW fw t) gW yReg rReg (work.take 80)
      (work.getD 80 0) (work.getD 81 0) (work.getD 82 0) (work.getD 83 0) (work.getD 84 0) (work.getD 85 0) ++
    [Instr.X gW] ++ (if t = 438 then [] else swapRegisters sW rReg yReg)

/-- Generic single-tick reverse multiplication cell supporting BOTH 2-chunk (`use2 = true`, `work.length = 129`, `ck2 = ck - 1`)
    and 3-chunk (`use2 = false`, `work.length = 86`, `ck`) on arbitrary physical register `rReg` and clean `work`. -/
def pmMulTickW (use2 : Bool) (ck fk fw : Nat) (yReg rReg work : List Wire) (t : Nat) (gW sW : Wire) : Program :=
  if t = 0 then []
  else if t = 1 then
    pmStep1Mul gW sW yReg rReg (work.take 84) (work.getD 84 0) (work.getD 85 0)
  else if use2 then
    (if t = 438 then [] else swapRegisters sW rReg yReg) ++
    WR2ATwoChunk.pmDoubleAdd2 (ck - 1) (pmMulTickFK fk t) (pmMulTickFW fw t) gW yReg rReg (work.take 123)
      (work.getD 123 0) (work.getD 124 0) (work.getD 125 0) (work.getD 126 0) (work.getD 127 0) (work.getD 128 0)
  else
    (if t = 438 then [] else swapRegisters sW rReg yReg) ++
    pmDoubleAdd (pmMulTickCK ck t) (pmMulTickFK fk t) (pmMulTickFW fw t) gW yReg rReg (work.take 80)
      (work.getD 80 0) (work.getD 81 0) (work.getD 82 0) (work.getD 83 0) (work.getD 84 0) (work.getD 85 0)

/-- Unfused group replay (`g = 0..34` with 2-chunk on `R1`+`work177`, or `g = 71..86` with 3-chunk on `R4`+`pmRemC345`). -/
def pmDivGroupW (use2 : Bool) (ck fk fw : Nat) (yReg rReg work : List Wire) (g : Nat) : Program :=
  MeasuredCodec5.decodeAt (groupMap g) ++
  pmDivTickW use2 ck fk fw yReg rReg work (5 * g + 1) (groupMap g 0) (groupMap g 1) ++
  pmDivTickW use2 ck fk fw yReg rReg work (5 * g + 2) (groupMap g 2) (groupMap g 3) ++
  pmDivTickW use2 ck fk fw yReg rReg work (5 * g + 3) (groupMap g 4) (groupMap g 5) ++
  pmDivTickW use2 ck fk fw yReg rReg work (5 * g + 4) (groupMap g 6) (groupMap g 7) ++
  pmDivTickW use2 ck fk fw yReg rReg work (5 * g + 5) (groupMap g 8) (groupMap g 9) ++
  MeasuredCodec5.encodeAt (groupMap g)

def pmMulGroupW (use2 : Bool) (ck fk fw : Nat) (yReg rReg work : List Wire) (g : Nat) : Program :=
  MeasuredCodec5.decodeAt (groupMap g) ++
  pmMulTickW use2 ck fk fw yReg rReg work (5 * g + 5) (groupMap g 8) (groupMap g 9) ++
  pmMulTickW use2 ck fk fw yReg rReg work (5 * g + 4) (groupMap g 6) (groupMap g 7) ++
  pmMulTickW use2 ck fk fw yReg rReg work (5 * g + 3) (groupMap g 4) (groupMap g 5) ++
  pmMulTickW use2 ck fk fw yReg rReg work (5 * g + 2) (groupMap g 2) (groupMap g 3) ++
  pmMulTickW use2 ck fk fw yReg rReg work (5 * g + 1) (groupMap g 0) (groupMap g 1) ++
  MeasuredCodec5.encodeAt (groupMap g)

/-- Fused 5-tick group body (`g = 35..70`): reads all 10 raw wires directly at `phi449 (History5.historyMap base (5*g+1) r)`
    with ZERO `MeasuredCodec5.decodeAt` and ZERO `MeasuredCodec5.encodeAt`! -/
def rawGroupMap (g : Nat) (r : Fin 10) : Wire :=
  phi449 (History5.historyMap base (5 * g + 1) r)

def pmDivFusedGroup (ck fk fw : Nat) (yReg : List Wire) (g : Nat) : Program :=
  let use2 := decide (g ≤ 46)
  let rReg := (pmRK (pmPhase (5 * g + 5))).map base
  let work := (workFusedK g).map base
  pmDivTickW use2 ck fk fw yReg rReg work (5 * g + 1) (rawGroupMap g 0) (rawGroupMap g 1) ++
  pmDivTickW use2 ck fk fw yReg rReg work (5 * g + 2) (rawGroupMap g 2) (rawGroupMap g 3) ++
  pmDivTickW use2 ck fk fw yReg rReg work (5 * g + 3) (rawGroupMap g 4) (rawGroupMap g 5) ++
  pmDivTickW use2 ck fk fw yReg rReg work (5 * g + 4) (rawGroupMap g 6) (rawGroupMap g 7) ++
  pmDivTickW use2 ck fk fw yReg rReg work (5 * g + 5) (rawGroupMap g 8) (rawGroupMap g 9)

def pmMulFusedGroup (ck fk fw : Nat) (yReg : List Wire) (g : Nat) : Program :=
  let use2 := decide (g ≤ 46)
  let rReg := (pmRK (pmPhase (5 * g + 5))).map base
  let work := (workFusedK g).map base
  pmMulTickW use2 ck fk fw yReg rReg work (5 * g + 5) (rawGroupMap g 8) (rawGroupMap g 9) ++
  pmMulTickW use2 ck fk fw yReg rReg work (5 * g + 4) (rawGroupMap g 6) (rawGroupMap g 7) ++
  pmMulTickW use2 ck fk fw yReg rReg work (5 * g + 3) (rawGroupMap g 4) (rawGroupMap g 5) ++
  pmMulTickW use2 ck fk fw yReg rReg work (5 * g + 2) (rawGroupMap g 2) (rawGroupMap g 3) ++
  pmMulTickW use2 ck fk fw yReg rReg work (5 * g + 1) (rawGroupMap g 0) (rawGroupMap g 1)

def pmDivCodec3GroupW (ck fk fw : Nat) (yReg rReg work : List Wire) : Program :=
  Codec3.decodeAt codec3Map ++
  pmDivTickW false ck fk fw yReg rReg work 436 (codec3Map 0) (codec3Map 1) ++
  pmDivTickW false ck fk fw yReg rReg work 437 (codec3Map 2) (codec3Map 3) ++
  pmDivTickW false ck fk fw yReg rReg work 438 (codec3Map 4) (codec3Map 5) ++
  Codec3.encodeAt codec3Map

def pmMulCodec3GroupW (ck fk fw : Nat) (yReg rReg work : List Wire) : Program :=
  Codec3.decodeAt codec3Map ++
  pmMulTickW false ck fk fw yReg rReg work 438 (codec3Map 4) (codec3Map 5) ++
  pmMulTickW false ck fk fw yReg rReg work 437 (codec3Map 2) (codec3Map 3) ++
  pmMulTickW false ck fk fw yReg rReg work 436 (codec3Map 0) (codec3Map 1) ++
  Codec3.encodeAt codec3Map

/-- Physical single forward step `i` (`177 ≤ i < 439`): `envTickFPhys i` + `packAfter1 i` (conjugated by `sig2F ∘ OB5.sig i`). -/
def envStepFPhys (i : Nat) : Program :=
  envTickFPhys env460.toWidths base (fun q => sig2F (OB5.sig i q)) i (cuccaroD i) ((carryPhysK i).map base) ++
    ECDSAAdd.renameProgram (fun q => sig2F (OB5.sig i q)) (packAfter1 base i)

/-- Physical single reverse step `i` (`177 ≤ i < 439`): `decodeBefore1 i` + `envTickRPhys i` (conjugated by `sig2F ∘ OB5.sig i`). -/
def envStepRPhys (i : Nat) : Program :=
  ECDSAAdd.renameProgram (fun q => sig2F (OB5.sig i q)) (decodeBefore1 base i) ++
    envTickRPhys env460.toWidths base (fun q => sig2F (OB5.sig i q)) i (cuccaroD i) ((carryPhysK i).map base)

/-- Forward interleaved step for tick `i` (`177 ≤ i < 439`) in `pmDiv460V2`. -/
def divInterleavedStep (ck fk fw : Nat) (yReg : List Wire) (i : Nat) : Program :=
  envStepFPhys i ++
  (if 180 ≤ i ∧ i ≤ 355 ∧ i % 5 = 0 then pmDivFusedGroup ck fk fw yReg (i / 5 - 1) else []) ++
  (if i = 281 then WR2ATwoChunk.moveReg (pmR1K.map base) (pmR2K.map base)
   else if i = 356 then WR2ATwoChunk.moveReg (pmR2K.map base) (pmR3K.map base)
   else if i = 396 then WR2ATwoChunk.moveReg (pmR3K.map base) (pmR4K.map base)
   else [])

/-- Reverse interleaved step for tick `i` (`438` down to `177`) in `pmMul460V2`. -/
def mulInterleavedStep (ck fk fw : Nat) (yReg : List Wire) (i : Nat) : Program :=
  (if i = 281 then WR2ATwoChunk.moveReg (pmR2K.map base) (pmR1K.map base)
   else if i = 356 then WR2ATwoChunk.moveReg (pmR3K.map base) (pmR2K.map base)
   else if i = 396 then WR2ATwoChunk.moveReg (pmR4K.map base) (pmR3K.map base)
   else []) ++
  (if 180 ≤ i ∧ i ≤ 355 ∧ i % 5 = 0 then pmMulFusedGroup ck fk fw yReg (i / 5 - 1) else []) ++
  envStepRPhys i

/-- Prefix of `pmForward460` up to `t = 177` (100% UNCHANGED!). -/
def pmForwardPre177 : Program :=
  ECDSAAdd.renameProgram swap1796 (NativeFirstDirect.forward base) ++
  envForwardOB5 env460.toWidths 1 1 ++
  [Instr.X (base 1028)] ++
  pmForwardHSegs hSegs440

/-- Suffix of `pmReverse460` from `t = 177` back to `0` (100% UNCHANGED!). -/
def pmReversePre177 : Program :=
  pmReverseHSegs hSegs440 ++
  [Instr.X (base 1028)] ++
  envReverseOB5 env460.toWidths 1 1 ++
  ECDSAAdd.renameProgram swap1796 (NativeFirstKnown.inverse base)

/-- WR 2A Full Checkpointed + 2-Chunk + Fused Division Walk. -/
def pmDiv460V2 (ck fk fw negFW : Nat) (yReg : List Wire) (isEven : Wire) : Program :=
  pmOddLiftPre negFW pmXReg yReg pmCarry255 isEven pmCin ++
  pmForwardPre177 ++
  (List.range 35).flatMap (pmDivGroupW true ck fk fw yReg (pmR1K.map base) (work177K.map base)) ++
  (List.range' 177 262).flatMap (divInterleavedStep ck fk fw yReg) ++
  ECDSAAdd.renameProgram sig2F (envClear env460 ++ envPackLast env460) ++
  (List.range' 71 16).flatMap (pmDivGroupW false ck fk fw yReg (pmR4K.map base) ((pmRemC345K.take 86).map base)) ++
  pmDivCodec3GroupW ck fk fw yReg (pmR4K.map base) ((pmRemC345K.take 86).map base) ++
  copyRegister none yReg (pmR4K.map base) ++
  pmReverse460 ++
  pmOddLiftPost negFW pmXReg pmCarry255 isEven pmCin

/-- WR 2A Full Checkpointed + 2-Chunk + Fused Multiplication Walk. -/
def pmMul460V2 (ck fk fw negFW : Nat) (yReg : List Wire) (isEven : Wire) : Program :=
  pmOddLiftPre negFW pmXReg yReg pmCarry255 isEven pmCin ++
  pmForward460 ++
  copyRegister none yReg (pmR4K.map base) ++
  pmMulCodec3GroupW ck fk fw yReg (pmR4K.map base) ((pmRemC345K.take 86).map base) ++
  (List.range' 71 16).reverse.flatMap (pmMulGroupW false ck fk fw yReg (pmR4K.map base) ((pmRemC345K.take 86).map base)) ++
  ECDSAAdd.renameProgram sig2F (envDecodeLast env460 ++ envClear env460) ++
  (List.range' 177 262).reverse.flatMap (mulInterleavedStep ck fk fw yReg) ++
  (List.range 35).reverse.flatMap (pmMulGroupW true ck fk fw yReg (pmR1K.map base) (work177K.map base)) ++
  pmReversePre177 ++
  pmOddLiftPost negFW pmXReg pmCarry255 isEven pmCin

/-- Core coupling invariant between physical WR 2A state `sP` and ideal `pmForward460` state `sI`! -/
def TwoStageCoupled (R : List Wire) (sP sI : State) : Prop :=
  (∀ w ∈ R, sI.basis w = false) ∧
  (∀ w ∈ pool1065, w ∉ R → sP.basis w = sI.basis w)

end WR2ATwoStage

namespace WR2ATwoStage
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Frontier.W ECDSAAdd.Frontier.W.ReverseCarry

theorem hcarry_cert : ∀ i ∈ List.range' 177 262,
    cuccaroD i + 2 ≤ env460.toWidths.postW i ∧
    (carryPhysK i).length + 1 + cuccaroD i = env460.toWidths.postW i := by
  intro i hi
  have hb : 177 ≤ i ∧ i < 439 := by simpa [List.mem_range'_1] using hi
  have hd2 := cuccaroD_bound_all i hi
  have hpw : env460.toWidths.postW i = Env460Walk.env460PostW i := rfl
  have hle : (carryPhysK i).length ≤ Env460Walk.env460PostW i - 1 :=
    takeFilter_length_le _ _ _
  have hpb := Env460Walk.env460PostW_bounds i hb.2
  rw [hpw]
  refine ⟨hd2, ?_⟩
  unfold cuccaroD; omega

theorem hwork_fused_cert : ∀ g ∈ List.range' 35 36,
    (workFusedK g).length = if g ≤ 46 then 129 else 86 := by
  intro g hg
  have h1 := List.all_eq_true.mp checkFused_all_b g hg
  simp only [checkFusedOne, Bool.and_eq_true, beq_iff_eq] at h1
  exact h1.1

theorem freeTickK_props (i : Nat) (hi : i ∈ List.range' 177 262) :
    (carryPhysK i).Nodup ∧
    ∀ k ∈ carryPhysK i, k ∈ pool1065K ∧ isInR (pmPhase i) k = false ∧
      isTickUsedLog i (ob5SigK i (sig2FK k)) = false := by
  have hb : 177 ≤ i ∧ i < 439 := by simpa [List.mem_range'_1] using hi
  have hph : pmPhase i < 4 := by unfold pmPhase; split_ifs <;> omega
  have hfp := freePoolK_props (pmPhase i) hph
  have hsub := takeFilter_sublist (isTickFreeFast i (env460StageWK i)) (Env460Walk.env460PostW i - 1) (freePoolK (pmPhase i))
  refine ⟨hfp.1.sublist hsub, fun k hk => ?_⟩
  have hm := takeFilter_mem _ _ _ k hk
  have hp := hfp.2 k hm.1
  exact ⟨(mem_pool1065K_iff k).mpr (inSubPoolAllK_imp_inPool1065K k hp.1), hp.2,
    isTickFreeFast_sound i _ k hb (stageW_le_161 i ⟨hb.1, by omega⟩) hp.1 hm.2⟩

theorem work177K_props :
    work177K.length = 129 ∧ work177K.Nodup ∧
    ∀ k ∈ work177K, k ∈ pool1065K ∧ isInR 0 k = false ∧
      isLiveLog 177 (ob5SigK 176 (sig2FK k)) = false ∧
      k ≠ clean345K.getD 342 0 ∧ k ≠ phi449K (codec3IdK 5) := by
  have hb := checkLayoutBase_true
  simp only [checkLayoutBase, Bool.and_eq_true, beq_iff_eq] at hb
  have hfp := freePoolK_props 0 (by decide)
  have hsub := takeFilter_sublist (fun k => isStageFreeFast 177 (env460StageWK 177) k && k != clean345K.getD 342 0 && k != phi449K (codec3IdK 5)) 129 freePool0K
  refine ⟨hb.1.1.2, hfp.1.sublist hsub, fun k hk => ?_⟩
  have hm := takeFilter_mem _ _ _ k hk
  simp only [Bool.and_eq_true, bne_iff_ne] at hm
  have hp := hfp.2 k hm.1
  have hl := isStageFreeFast_sound 177 _ k ⟨by omega, by omega⟩ (stageW_le_161 177 ⟨by omega, by omega⟩) hp.1 hm.2.1.1
  exact ⟨(mem_pool1065K_iff k).mpr (inSubPoolAllK_imp_inPool1065K k hp.1), hp.2, hl, hm.2.1.2, hm.2.2⟩

theorem workFusedK_props (g : Nat) (hg : g ∈ List.range' 35 36) :
    (workFusedK g).length = (if g ≤ 46 then 129 else 86) ∧ (workFusedK g).Nodup ∧
    ∀ k ∈ workFusedK g, k ∈ pool1065K ∧ isInR (pmPhase (5 * g + 5)) k = false ∧
      isLiveLog (5 * g + 6) (ob5SigK (5 * g + 5) (sig2FK k)) = false := by
  have hb : 35 ≤ g ∧ g < 71 := by simpa [List.mem_range'_1] using hg
  have hph : pmPhase (5 * g + 5) < 4 := by unfold pmPhase; split_ifs <;> omega
  have hfp := freePoolK_props (pmPhase (5 * g + 5)) hph
  have hsub := takeFilter_sublist (isStageFreeFast (5 * g + 6) (env460StageWK (5 * g + 6)))
    (if g ≤ 46 then 129 else 86) (freePoolK (pmPhase (5 * g + 5)))
  refine ⟨hwork_fused_cert g hg, hfp.1.sublist hsub, fun k hk => ?_⟩
  have hm := takeFilter_mem _ _ _ k hk
  have hp := hfp.2 k hm.1
  have hl := isStageFreeFast_sound (5 * g + 6) _ k ⟨by omega, by omega⟩
    (stageW_le_161 (5 * g + 6) ⟨by omega, by omega⟩) hp.1 hm.2
  rw [show 5 * g + 6 - 1 = 5 * g + 5 by omega] at hl
  exact ⟨(mem_pool1065K_iff k).mpr (inSubPoolAllK_imp_inPool1065K k hp.1), hp.2, hl⟩

/-- Extract all layout-certificate facts in one theorem (exact same signature as before!). -/
theorem layout_cert_facts :
    (∀ ph < 4, (pmRK ph).length = 256 ∧ (pmRK ph).Nodup ∧
      (∀ k ∈ pmRK ph, inPool1065K k = true ∧ isInR ph k = true) ∧
      isInR ph (clean345K.getD 342 0) = false ∧ isInR ph (phi449K (codec3IdK 5)) = false) ∧
    (∀ k ∈ pmR4K, inClean345K k = true) ∧
    pmRemC345K.length = 87 ∧ pmRemC345K.Nodup ∧
    (∀ k ∈ pmRemC345K, inClean345K k = true ∧ isInR 3 k = false) ∧
    pmRemC345K.getD 86 0 = clean345K.getD 342 0 ∧
    work177K.length = 129 ∧
    isLiveLog 177 (ob5SigK 176 (sig2FK (clean345K.getD 342 0))) = false ∧
    isLiveLog 177 (ob5SigK 176 (sig2FK (phi449K (codec3IdK 5)))) = false ∧
    (∀ k ∈ pmR1K, isLiveLog 177 (ob5SigK 176 (sig2FK k)) = false) ∧
    (∀ k ∈ pmR2K, isLiveLog 282 (ob5SigK 281 (sig2FK k)) = false) ∧
    (∀ k ∈ pmR3K, isLiveLog 357 (ob5SigK 356 (sig2FK k)) = false) ∧
    (∀ k ∈ pmR4K, isLiveLog 397 (ob5SigK 396 (sig2FK k)) = false) ∧
    (∀ i ∈ List.range' 177 262,
      (∀ k ∈ pmRK (pmPhase i), isTickUsedLog i (ob5SigK i (sig2FK k)) = false ∧
        isLiveLog i (ob5SigK (i - 1) (sig2FK k)) = false) ∧
      1 ≤ (carryPhysK i).length) ∧
    (∀ g ∈ List.range' 35 36,
      (∀ k ∈ pmRK (pmPhase (5 * g + 5)), isLiveLog (5 * g + 6) (ob5SigK (5 * g + 5) (sig2FK k)) = false) ∧
      (if g ≤ 46 then 129 else 86) ≤ (workFusedK g).length ∧
      (∀ r : Fin 10,
        let l := History5.historyId (5 * g + 1) r
        let p := phi449K l
        sig2FK (ob5SigK (5 * g + 5) l) = p ∧ isLiveLog (5 * g + 6) l = true ∧ isInR (pmPhase (5 * g + 5)) p = false)) := by
  have h := checkLayoutBase_true
  simp only [checkLayoutBase, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  refine ⟨fun ph hph => by have p := pmRK_props ph hph; exact ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩,
    fun k hk => List.all_eq_true.mp h.1.1.1.1.1.1.1 k hk,
    h.1.1.1.1.1.1.2,
    nodup11_true _ h.1.1.1.1.1.2,
    fun k hk => by
      have := List.all_eq_true.mp h.1.1.1.1.2 k hk
      simpa only [Bool.and_eq_true, Bool.not_eq_true'] using this,
    h.1.1.1.2,
    h.1.1.2,
    h.1.2,
    h.2,
    fun k hk => (pmR_phase_free_tick 177 ⟨by omega, by omega⟩ k (by simpa [pmPhase] using hk)).2,
    fun k hk => (pmR_phase_free_tick 282 ⟨by omega, by omega⟩ k (by simpa [pmPhase] using hk)).2,
    fun k hk => (pmR_phase_free_tick 357 ⟨by omega, by omega⟩ k (by simpa [pmPhase] using hk)).2,
    fun k hk => (pmR_phase_free_tick 397 ⟨by omega, by omega⟩ k (by simpa [pmPhase] using hk)).2,
    fun i hi => by
      have hb : 177 ≤ i ∧ i < 439 := by simpa [List.mem_range'_1] using hi
      have hc := hcarry_cert i hi
      refine ⟨fun k hk => pmR_phase_free_tick i hb k hk, by omega⟩,
    fun g hg => by
      have hb : 35 ≤ g ∧ g < 71 := by simpa [List.mem_range'_1] using hg
      have h1 := List.all_eq_true.mp checkFused_all_b g hg
      simp only [checkFusedOne, Bool.and_eq_true, beq_iff_eq] at h1
      refine ⟨fun k hk => pmR_phase_free_next (5 * g + 5) ⟨by omega, by omega⟩ k hk,
        by omega, fun r => ?_⟩
      have h2 := List.all_eq_true.mp h1.2 r.val (List.mem_range.mpr r.isLt)
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h2
      have hid : (if r.val % 2 = 0 then 5 * g + 1 + r.val / 2 else 1028 + 5 * g + 1 + r.val / 2) =
          History5.historyId (5 * g + 1) r := by
        unfold History5.historyId; rfl
      rw [hid] at h2
      exact ⟨h2.1.1.1, h2.1.1.2, h2.1.2⟩⟩

theorem layout_extra_facts :
    (∀ g < 35, ∀ r : Fin 10,
      isInR 0 (groupMapK g r) = false ∧
      groupMapK g r ∉ work177K ∧
      (r.val ≠ 5 → r.val ≠ 9 →
        sig2FK (ob5SigK 176 (historyIdK (5 * g + 1) r)) = phi449K (historyIdK (5 * g + 1) r) ∧
        isLiveLog 177 (historyIdK (5 * g + 1) r) = true)) ∧
    (∀ g ∈ List.range' 71 16, ∀ r : Fin 10,
      isInR 3 (groupMapK g r) = false ∧ groupMapK g r ∉ pmRemC345K.take 86) ∧
    (∀ r : Fin 6,
      isInR 3 (codec3MapK r) = false ∧ codec3MapK r ∉ pmRemC345K.take 86) ∧
    (∀ g ∈ List.range' 35 36, ∀ r : Fin 10,
      inPool1065K (phi449K (historyIdK (5 * g + 1) r)) = true) ∧
    (∀ k ∈ pmR1K, isLiveLog 282 (ob5SigK 281 (sig2FK k)) = false) ∧
    (∀ k ∈ pmR2K, isLiveLog 357 (ob5SigK 356 (sig2FK k)) = false) ∧
    (∀ k ∈ pmR3K, isLiveLog 397 (ob5SigK 396 (sig2FK k)) = false) ∧
    (∀ k ∈ pmR4K, isLiveLog 439 (ob5SigK 438 (sig2FK k)) = false) ∧
    isInR 3 (phi449K 438) = false ∧ isInR 3 (phi449K 439) = false ∧ isInR 3 (phi449K 770) = false ∧
    (∀ i ∈ List.range' 177 262,
      (∀ l ∈ List.range' i (env460StageWK i + 1), inPool1065K (sig2FK (ob5SigK i l)) = true) ∧
      (∀ l ∈ List.range' 770 (env460StageWK i), inPool1065K (sig2FK (ob5SigK i l)) = true) ∧
      inPool1065K (sig2FK (ob5SigK i (1028 + i - 1))) = true ∧
      inPool1065K (sig2FK (ob5SigK i (1028 + i))) = true ∧
      (i % 5 = 1 → ∀ r : Fin 10,
        inPool1065K (sig2FK (ob5SigK i (historyIdK (i - 5) r))) = true ∧
        isInR (pmPhase i) (sig2FK (ob5SigK i (historyIdK (i - 5) r))) = false)) := by
  have h := checkExtraBase_true
  simp only [checkExtraBase, Bool.and_eq_true, Bool.not_eq_true'] at h
  have hlf := layout_cert_facts
  have hrem_len : pmRemC345K.length = 87 := hlf.2.2.1
  have hrem_nd : pmRemC345K.Nodup := hlf.2.2.2.1
  have hrem_in : ∀ k ∈ pmRemC345K, inClean345K k = true := fun k hk => (hlf.2.2.2.2.1 k hk).1
  have hrem_86 : pmRemC345K.getD 86 0 = clean345K.getD 342 0 := hlf.2.2.2.2.2.1
  have hc342_not_take86 : clean345K.getD 342 0 ∉ pmRemC345K.take 86 := by
    intro hm
    obtain ⟨idx, hidx, hval⟩ := List.getElem_of_mem hm
    have hidx86 : idx < 86 := by simp [hrem_len] at hidx; exact hidx
    rw [List.getElem_take] at hval
    have h86_eq : pmRemC345K[86]'(by omega) = clean345K.getD 342 0 := by
      rw [← hrem_86, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    have hinj := List.nodup_iff_injective_getElem.mp hrem_nd
    have hfin : (⟨idx, by omega⟩ : Fin pmRemC345K.length) = ⟨86, by omega⟩ := hinj (hval.trans h86_eq.symm)
    simp at hfin; omega
  refine ⟨fun g hg r => ?_, fun g hg r => ?_, fun r => ?_, fun g hg r => ?_,
    fun k hk => pmR_phase_free_next 281 ⟨by omega, by omega⟩ k (by simpa [pmPhase] using hk),
    fun k hk => pmR_phase_free_next 356 ⟨by omega, by omega⟩ k (by simpa [pmPhase] using hk),
    fun k hk => pmR_phase_free_next 396 ⟨by omega, by omega⟩ k (by simpa [pmPhase] using hk),
    fun k hk => pmR_phase_free_next 438 ⟨by omega, by omega⟩ k (by simpa [pmPhase] using hk),
    h.1.1.1.2, h.1.1.2, h.1.2, fun i hi => ?_⟩
  · have h1 := List.all_eq_true.mp (List.all_eq_true.mp h.1.1.1.1.1.1 g (List.mem_range.mpr hg)) r (List.mem_finRange r)
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at h1
    refine ⟨h1.1, fun hm => ?_, fun h5 h9 => ?_⟩
    · have hw := work177K_props.2.2 _ hm
      rcases h1.2 with (he5 | he9) | hok
      · have hgm : groupMapK g r = clean345K.getD 342 0 := by simp [groupMapK, he5]
        exact hw.2.2.2.1 hgm
      · have hgm : groupMapK g r = phi449K (codec3IdK 5) := by simp [groupMapK, he9]
        exact hw.2.2.2.2 hgm
      · have h5 : r.val ≠ 5 := by
          intro he5; have hgm : groupMapK g r = clean345K.getD 342 0 := by simp [groupMapK, he5]
          exact hw.2.2.2.1 hgm
        have h9 : r.val ≠ 9 := by
          intro he9; have hgm : groupMapK g r = phi449K (codec3IdK 5) := by simp [groupMapK, he9]
          exact hw.2.2.2.2 hgm
        have hgm : groupMapK g r = phi449K (historyIdK (5 * g + 1) r) := by simp [groupMapK, h5, h9]
        have hinv : ob5SigK 176 (sig2FK (groupMapK g r)) = historyIdK (5 * g + 1) r := by
          rw [hgm]
          have h1s : sig2F (OB5.sig 176 (base (historyIdK (5 * g + 1) r))) = base (phi449K (historyIdK (5 * g + 1) r)) := by
            rw [ob5_sig_base_eq 176 _ (by omega), sig2F_base, hok.1]
          have h2s := congrArg (fun w => OB5.sig 176 (sig2F w)) h1s
          dsimp only at h2s
          rw [sig2F_invol, OB5.sig_invol 176 (by omega), sig2F_base, ob5_sig_base_eq 176 _ (by omega)] at h2s
          exact (MappedCompressed.base_injective h2s).symm
        have hnl := hw.2.2.1
        unfold isLiveLog at hnl
        rw [hinv, hok.2] at hnl; cases hnl
    · rcases h1.2 with (he5 | he9) | hok
      · exact absurd he5 h5
      · exact absurd he9 h9
      · exact hok
  · have h1 := List.all_eq_true.mp (List.all_eq_true.mp h.1.1.1.1.1.2 g hg) r (List.mem_finRange r)
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at h1
    refine ⟨h1.1, fun hm => ?_⟩
    rcases h1.2 with he5 | hnc
    · have hgm : groupMapK g r = clean345K.getD 342 0 := by simp [groupMapK, he5]
      rw [hgm] at hm; exact hc342_not_take86 hm
    · have hcl := hrem_in _ (List.mem_of_mem_take hm)
      rw [hnc] at hcl; cases hcl
  · have h1 := List.all_eq_true.mp h.1.1.1.1.2 r (List.mem_finRange r)
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
    exact ⟨h1.1, fun hm => by have hcl := hrem_in _ (List.mem_of_mem_take hm); rw [h1.2] at hcl; cases hcl⟩
  · have h1 := List.all_eq_true.mp checkFused_all_b g hg
    simp only [checkFusedOne, Bool.and_eq_true] at h1
    have h2 := List.all_eq_true.mp h1.2 r.val (List.mem_range.mpr r.isLt)
    simp only [Bool.and_eq_true] at h2
    have hid : (if (r.val % 2 == 0) = true then 5 * g + 1 + r.val / 2 else 1028 + 5 * g + 1 + r.val / 2) =
        historyIdK (5 * g + 1) r := by
      unfold historyIdK; simp only [beq_iff_eq]; split_ifs <;> omega
    rw [hid] at h2
    exact h2.2
  · have hb : 177 ≤ i ∧ i < 439 := by simpa [List.mem_range'_1] using hi
    refine ⟨fun l hl => inPool1065K_tick_low i l hb (by have := List.mem_range'_1.mp hl; omega),
      fun l hl => inPool1065K_tick_b i l hb (by have := List.mem_range'_1.mp hl; omega),
      inPool1065K_tick_hist i (1028 + i - 1) hb (by omega),
      inPool1065K_tick_hist i (1028 + i) hb (by omega),
      fun hmod r => ?_⟩
    have hj_lt : (i - 181) / 5 < 52 := by omega
    have hi_eq : 181 + 5 * ((i - 181) / 5) = i := by omega
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp h.2 ((i - 181) / 5) (List.mem_range.mpr hj_lt)) r (List.mem_finRange r)
    rw [hi_eq] at h1
    simpa only [Bool.and_eq_true, Bool.not_eq_true'] using h1

theorem pmRemC345K_take86_props :
    (pmRemC345K.take 86).length = 86 ∧ (pmRemC345K.take 86).Nodup ∧
    ∀ k ∈ pmRemC345K.take 86, inClean345K k = true ∧ k ∈ pool1065K ∧ isInR 3 k = false := by
  have hlf := layout_cert_facts
  have h87 : pmRemC345K.length = 87 := hlf.2.2.1
  have hnd : pmRemC345K.Nodup := hlf.2.2.2.1
  refine ⟨by simp [h87], hnd.sublist (List.take_sublist _ _), fun k hk => ?_⟩
  have hmem := List.mem_of_mem_take hk
  have hp := hlf.2.2.2.2.1 k hmem
  have hcl_mem : k ∈ clean345K := List.contains_iff_mem.mp (List.all_eq_true.mp pmR4_rem_sub_clean345K.2 k hmem)
  have hk_pool : k ∈ pool1065K := (mem_pool1065K_iff k).mpr (clean345K_sub_pool1065K k hcl_mem)
  exact ⟨hp.1, hk_pool, hp.2⟩

theorem pmRK_pool_mem (ph : Nat) (hph : ph < 4) :
    ∀ w ∈ (pmRK ph).map base, w ∈ pool1065 := fun w hw => by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw
  exact List.mem_map.mpr ⟨k, (mem_pool1065K_iff k).mpr ((pmRK_props ph hph).2.2.1 k hk).1, rfl⟩

theorem rawGroupMap_eq_base (g : Nat) (r : Fin 10) :
    rawGroupMap g r = base (phi449K (historyIdK (5 * g + 1) r)) := by
  unfold rawGroupMap
  rw [History5.historyMap, historyId_eq_K, phi449_base]

theorem rawGroupMap_injective (g : Nat) (hg : g < 87) : Function.Injective (rawGroupMap g) := by
  intro r1 r2 heq
  rw [rawGroupMap_eq_base, rawGroupMap_eq_base] at heq
  have h1 := MappedCompressed.base_injective heq
  have h2 : phi449 (base (historyIdK (5 * g + 1) r1)) = phi449 (base (historyIdK (5 * g + 1) r2)) := by
    rw [phi449_base, phi449_base, h1]
  have h3 := congrArg phi449Inv h2
  rw [phi449_left_inv, phi449_left_inv] at h3
  have h4 := MappedCompressed.base_injective h3
  have hr1 := r1.isLt; have hr2 := r2.isLt
  unfold historyIdK at h4; split_ifs at h4 <;> (apply Fin.ext; omega)

theorem rawGroupMap_props (g : Nat) (hg : g ∈ List.range' 35 36) :
    (∀ r : Fin 10, rawGroupMap g r ∈ pool1065) ∧
    (∀ r : Fin 10, rawGroupMap g r ∉ (pmRK (pmPhase (5 * g + 5))).map base) ∧
    (∀ r : Fin 10, rawGroupMap g r ∉ (workFusedK g).map base) ∧
    Function.Injective (rawGroupMap g) := by
  have hb : 35 ≤ g ∧ g < 71 := by simpa [List.mem_range'_1] using hg
  have hph : pmPhase (5 * g + 5) < 4 := by unfold pmPhase; split_ifs <;> omega
  have hlf := (layout_cert_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2 g hg).2.2
  have hex := layout_extra_facts.2.2.2.1 g hg
  have hwf := workFusedK_props g hg
  refine ⟨fun r => ?_, fun r hm => ?_, fun r hm => ?_, rawGroupMap_injective g (by omega)⟩
  · rw [rawGroupMap_eq_base]; exact List.mem_map.mpr ⟨_, (mem_pool1065K_iff _).mpr (hex r), rfl⟩
  · rw [rawGroupMap_eq_base] at hm
    obtain ⟨k, hk, he⟩ := List.mem_map.mp hm
    have hkeq := MappedCompressed.base_injective he
    have hr_in := ((pmRK_props _ hph).2.2.1 k hk).2
    have hlf_r := hlf r
    rw [historyId_eq_K] at hlf_r
    rw [hkeq, hlf_r.2.2] at hr_in; cases hr_in
  · rw [rawGroupMap_eq_base] at hm
    obtain ⟨k, hk, he⟩ := List.mem_map.mp hm
    have hkeq := MappedCompressed.base_injective he
    have hw_nl := (hwf.2.2 k hk).2.2
    have hlf_r := hlf r
    rw [historyId_eq_K] at hlf_r
    have hinv : ob5SigK (5 * g + 5) (sig2FK (phi449K (historyIdK (5 * g + 1) r))) = historyIdK (5 * g + 1) r := by
      have h511 : 5 * g + 5 ≤ 511 := by omega
      have h1 : sig2F (OB5.sig (5 * g + 5) (base (historyIdK (5 * g + 1) r))) = base (phi449K (historyIdK (5 * g + 1) r)) := by
        rw [ob5_sig_base_eq _ _ h511, sig2F_base, hlf_r.1]
      have h2 := congrArg (fun w => OB5.sig (5 * g + 5) (sig2F w)) h1
      dsimp only at h2
      rw [sig2F_invol, OB5.sig_invol _ h511, sig2F_base, ob5_sig_base_eq _ _ h511] at h2
      exact (MappedCompressed.base_injective h2).symm
    rw [hkeq, hinv, hlf_r.2.1] at hw_nl; cases hw_nl

/-- Reusable `Nodup` builder for `a :: b :: (yReg ++ rReg ++ work)`. -/
theorem nodup_pair_y_r_w (a b : Wire) (yReg rReg work : List Wire)
    (hab : a ≠ b) (hy_nd : yReg.Nodup) (hr_nd : rReg.Nodup) (hw_nd : work.Nodup)
    (hy_disj : ∀ w ∈ yReg, w ∉ pool1065)
    (ha_pool : a ∈ pool1065) (hb_pool : b ∈ pool1065)
    (hr_pool : ∀ w ∈ rReg, w ∈ pool1065) (hw_pool : ∀ w ∈ work, w ∈ pool1065)
    (ha_nr : a ∉ rReg) (hb_nr : b ∉ rReg) (ha_nw : a ∉ work) (hb_nw : b ∉ work)
    (hrw_disj : ∀ w ∈ work, w ∉ rReg) :
    (a :: b :: (yReg ++ rReg ++ work)).Nodup := by
  have hy_nr : ∀ w ∈ yReg, w ∉ rReg := fun w hw hm => hy_disj w hw (hr_pool w hm)
  have hy_nw : ∀ w ∈ yReg, w ∉ work := fun w hw hm => hy_disj w hw (hw_pool w hm)
  have ha_ny : a ∉ yReg := fun hm => hy_disj a hm ha_pool
  have hb_ny : b ∉ yReg := fun hm => hy_disj b hm hb_pool
  have hnd_rw : (rReg ++ work).Nodup := List.nodup_append'.mpr ⟨hr_nd, hw_nd, fun w hr hw => hrw_disj w hw hr⟩
  have hnd_yrw : (yReg ++ rReg ++ work).Nodup := by
    rw [List.append_assoc]
    exact List.nodup_append'.mpr ⟨hy_nd, hnd_rw, fun w hy hrw =>
      (List.mem_append.mp hrw).elim (hy_nr w hy) (hy_nw w hy)⟩
  refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, hnd_yrw⟩⟩
  · simp only [List.mem_cons, List.mem_append, not_or]
    exact ⟨hab, ⟨ha_ny, ha_nr⟩, ha_nw⟩
  · simp only [List.mem_append, not_or]
    exact ⟨⟨hb_ny, hb_nr⟩, hb_nw⟩

theorem nodup_sw_of_pair (a b : Wire) (yReg rReg work : List Wire)
    (hnd : (a :: b :: (yReg ++ rReg ++ work)).Nodup) :
    (b :: (rReg ++ yReg)).Nodup := by
  have hcnt := List.nodup_iff_count.mp hnd
  apply List.nodup_iff_count.mpr; intro u; have := hcnt u
  simp only [List.count_cons, List.count_append] at this ⊢; omega

theorem wr2a_g0_disj (yReg : List Wire) (hy_nd : yReg.Nodup) (hy_disj : ∀ w ∈ yReg, w ∉ pool1065)
    (g : Nat) (hg : g < 35) :
    (∀ r : Fin 10, groupMap g r ∉ pmR1K.map base ∧ groupMap g r ∉ yReg ∧ groupMap g r ∉ work177K.map base) ∧
    (∀ j : Fin 5, (groupMap g ⟨2 * j.val, by omega⟩ :: groupMap g ⟨2 * j.val + 1, by omega⟩ ::
      (yReg ++ pmR1K.map base ++ work177K.map base)).Nodup) := by
  have hR0 := pmRK_props 0 (by decide)
  have hw := work177K_props
  have hgm := groupMap_props g (by omega)
  have hdisj : ∀ r : Fin 10, groupMap g r ∉ pmR1K.map base ∧ groupMap g r ∉ yReg ∧ groupMap g r ∉ work177K.map base := by
    intro r
    have hex := layout_extra_facts.1 g hg r
    refine ⟨fun hm => ?_, fun hm => hy_disj _ hm (hgm.1 r), fun hm => ?_⟩
    · rw [groupMap_eq_base] at hm
      obtain ⟨k, hk, he⟩ := List.mem_map.mp hm
      have hkeq := MappedCompressed.base_injective he
      have hin := (hR0.2.2.1 k hk).2
      rw [hkeq, hex.1] at hin; cases hin
    · rw [groupMap_eq_base] at hm
      obtain ⟨k, hk, he⟩ := List.mem_map.mp hm
      exact hex.2.1 (MappedCompressed.base_injective he ▸ hk)
  refine ⟨hdisj, fun j => ?_⟩
  apply nodup_pair_y_r_w _ _ yReg (pmR1K.map base) (work177K.map base)
    (fun he => by have := hgm.2.2.1 he; simp [Fin.ext_iff] at this)
    hy_nd (hR0.2.1.map MappedCompressed.base_injective) (hw.2.1.map MappedCompressed.base_injective)
    hy_disj (hgm.1 _) (hgm.1 _) (pmRK_pool_mem 0 (by decide))
    (fun w hwm => by obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hwm; exact List.mem_map.mpr ⟨k, (hw.2.2 k hk).1, rfl⟩)
    (hdisj _).1 (hdisj _).1 (hdisj _).2.2 (hdisj _).2.2
    (fun w hwm hmr => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hwm
      obtain ⟨k', hk', he⟩ := List.mem_map.mp hmr
      have hkk := MappedCompressed.base_injective he; rw [hkk] at hk'
      have h1 := (hw.2.2 k hk).2.1; have h2 := (hR0.2.2.1 k hk').2; rw [h1] at h2; cases h2)

theorem wr2a_gf_disj (yReg : List Wire) (hy_nd : yReg.Nodup) (hy_disj : ∀ w ∈ yReg, w ∉ pool1065)
    (g : Nat) (hg : g ∈ List.range' 35 36) :
    ∀ j : Fin 5, (rawGroupMap g ⟨2 * j.val, by omega⟩ :: rawGroupMap g ⟨2 * j.val + 1, by omega⟩ ::
      (yReg ++ (pmRK (pmPhase (5 * g + 5))).map base ++ (workFusedK g).map base)).Nodup := by
  have hb : 35 ≤ g ∧ g < 71 := by simpa [List.mem_range'_1] using hg
  have hph : pmPhase (5 * g + 5) < 4 := by unfold pmPhase; split_ifs <;> omega
  have hRp := pmRK_props _ hph
  have hwf := workFusedK_props g hg
  have hrg := rawGroupMap_props g hg
  intro j
  apply nodup_pair_y_r_w _ _ yReg ((pmRK (pmPhase (5 * g + 5))).map base) ((workFusedK g).map base)
    (fun he => by have := hrg.2.2.2 he; simp [Fin.ext_iff] at this)
    hy_nd (hRp.2.1.map MappedCompressed.base_injective) (hwf.2.1.map MappedCompressed.base_injective)
    hy_disj (hrg.1 _) (hrg.1 _) (pmRK_pool_mem _ hph)
    (fun w hwm => by obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hwm; exact List.mem_map.mpr ⟨k, (hwf.2.2 k hk).1, rfl⟩)
    (hrg.2.1 _) (hrg.2.1 _) (hrg.2.2.1 _) (hrg.2.2.1 _)
    (fun w hwm hmr => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hwm
      obtain ⟨k', hk', he⟩ := List.mem_map.mp hmr
      have hkk := MappedCompressed.base_injective he; rw [hkk] at hk'
      have h1 := (hwf.2.2 k hk).2.1; have h2 := (hRp.2.2.1 k hk').2; rw [h1] at h2; cases h2)

theorem wr2a_g71_disj (yReg : List Wire) (hy_nd : yReg.Nodup) (hy_disj : ∀ w ∈ yReg, w ∉ pool1065)
    (g : Nat) (hg : g ∈ List.range' 71 16) :
    (∀ r : Fin 10, groupMap g r ∉ pmR4K.map base ∧ groupMap g r ∉ yReg ∧ groupMap g r ∉ (pmRemC345K.take 86).map base) ∧
    (∀ j : Fin 5, (groupMap g ⟨2 * j.val, by omega⟩ :: groupMap g ⟨2 * j.val + 1, by omega⟩ ::
      (yReg ++ pmR4K.map base ++ (pmRemC345K.take 86).map base)).Nodup) := by
  have hb : 71 ≤ g ∧ g < 87 := by simpa [List.mem_range'_1] using hg
  have hR3 := pmRK_props 3 (by decide)
  have hrem := pmRemC345K_take86_props
  have hgm := groupMap_props g hb.2
  have hdisj : ∀ r : Fin 10, groupMap g r ∉ pmR4K.map base ∧ groupMap g r ∉ yReg ∧ groupMap g r ∉ (pmRemC345K.take 86).map base := by
    intro r
    have hex := layout_extra_facts.2.1 g hg r
    refine ⟨fun hm => ?_, fun hm => hy_disj _ hm (hgm.1 r), fun hm => ?_⟩
    · rw [groupMap_eq_base] at hm
      obtain ⟨k, hk, he⟩ := List.mem_map.mp hm
      have hkeq := MappedCompressed.base_injective he
      have hin := (hR3.2.2.1 k hk).2
      rw [hkeq, hex.1] at hin; cases hin
    · rw [groupMap_eq_base] at hm
      obtain ⟨k, hk, he⟩ := List.mem_map.mp hm
      exact hex.2 (MappedCompressed.base_injective he ▸ hk)
  refine ⟨hdisj, fun j => ?_⟩
  apply nodup_pair_y_r_w _ _ yReg (pmR4K.map base) ((pmRemC345K.take 86).map base)
    (fun he => by have := hgm.2.2.1 he; simp [Fin.ext_iff] at this)
    hy_nd (hR3.2.1.map MappedCompressed.base_injective) (hrem.2.1.map MappedCompressed.base_injective)
    hy_disj (hgm.1 _) (hgm.1 _) (pmRK_pool_mem 3 (by decide))
    (fun w hwm => by obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hwm; exact List.mem_map.mpr ⟨k, (hrem.2.2 k hk).2.1, rfl⟩)
    (hdisj _).1 (hdisj _).1 (hdisj _).2.2 (hdisj _).2.2
    (fun w hwm hmr => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hwm
      obtain ⟨k', hk', he⟩ := List.mem_map.mp hmr
      have hkk := MappedCompressed.base_injective he; rw [hkk] at hk'
      have h1 := (hrem.2.2 k hk).2.2; have h2 := (hR3.2.2.1 k hk').2; rw [h1] at h2; cases h2)

theorem wr2a_c3_disj (yReg : List Wire) (hy_nd : yReg.Nodup) (hy_disj : ∀ w ∈ yReg, w ∉ pool1065) :
    (∀ r : Fin 6, codec3Map r ∉ pmR4K.map base ∧ codec3Map r ∉ yReg ∧ codec3Map r ∉ (pmRemC345K.take 86).map base) ∧
    (∀ j : Fin 3, (codec3Map ⟨2 * j.val, by omega⟩ :: codec3Map ⟨2 * j.val + 1, by omega⟩ ::
      (yReg ++ pmR4K.map base ++ (pmRemC345K.take 86).map base)).Nodup) := by
  have hR3 := pmRK_props 3 (by decide)
  have hrem := pmRemC345K_take86_props
  have hc3 := codec3Map_props
  have hdisj : ∀ r : Fin 6, codec3Map r ∉ pmR4K.map base ∧ codec3Map r ∉ yReg ∧ codec3Map r ∉ (pmRemC345K.take 86).map base := by
    intro r
    have hex := layout_extra_facts.2.2.1 r
    refine ⟨fun hm => ?_, fun hm => hy_disj _ hm (hc3.1 r), fun hm => ?_⟩
    · rw [codec3Map_eq_base] at hm
      obtain ⟨k, hk, he⟩ := List.mem_map.mp hm
      have hkeq := MappedCompressed.base_injective he
      have hin := (hR3.2.2.1 k hk).2
      rw [hkeq, hex.1] at hin; cases hin
    · rw [codec3Map_eq_base] at hm
      obtain ⟨k, hk, he⟩ := List.mem_map.mp hm
      exact hex.2 (MappedCompressed.base_injective he ▸ hk)
  refine ⟨hdisj, fun j => ?_⟩
  apply nodup_pair_y_r_w _ _ yReg (pmR4K.map base) ((pmRemC345K.take 86).map base)
    (fun he => by have := hc3.2.2.1 he; simp [Fin.ext_iff] at this)
    hy_nd (hR3.2.1.map MappedCompressed.base_injective) (hrem.2.1.map MappedCompressed.base_injective)
    hy_disj (hc3.1 _) (hc3.1 _) (pmRK_pool_mem 3 (by decide))
    (fun w hwm => by obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hwm; exact List.mem_map.mpr ⟨k, (hrem.2.2 k hk).2.1, rfl⟩)
    (hdisj _).1 (hdisj _).1 (hdisj _).2.2 (hdisj _).2.2
    (fun w hwm hmr => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hwm
      obtain ⟨k', hk', he⟩ := List.mem_map.mp hmr
      have hkk := MappedCompressed.base_injective he; rw [hkk] at hk'
      have h1 := (hrem.2.2 k hk).2.2; have h2 := (hR3.2.2.1 k hk').2; rw [h1] at h2; cases h2)

theorem pmR4K_sub_clean345 : ∀ w ∈ pmR4K.map base, w ∈ clean345 := fun w hw => by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw
  exact List.mem_map.mpr ⟨k, List.contains_iff_mem.mp (List.all_eq_true.mp pmR4_rem_sub_clean345K.1 k hk), rfl⟩

theorem pmRemC345K_sub_clean345 : ∀ w ∈ pmRemC345K.map base, w ∈ clean345 := fun w hw => by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw
  exact List.mem_map.mpr ⟨k, List.contains_iff_mem.mp (List.all_eq_true.mp pmR4_rem_sub_clean345K.2 k hk), rfl⟩

end WR2ATwoStage

end
end ShorECDLP.Entrant.PMFusedWalk
